From Minks Require Import all.
From MinksExamples Require Import Algebra.
From MinksTests Require Import ComponentInference.

(** Distinct point keys stay distinct. Renames follow the original
    projection even through a transparent key view. *)

Minks.Resolve Ring from Rng.
Minks.Resolve ViewHasMul from Ring.
Fail Minks.Resolve HasPoint from Group.
Fail Minks.Resolve Monoid from Group using hasNeg auto.

Elpi Query minks.diagnose lp:{{
  sigma ring points view\
    diagnose [str "Ring", str "from", str "Rng"] ring,
    std.mem ring (pr "hasOne" missing),
    std.mem ring (pr "isUnitAt" (blocked ["hasOne"])),
    std.mem ring (pr "hasZero" (supplied "Rng.hasZero")),
    diagnose [str "TwoPoints", str "from", str "PointedSetC"] points,
    std.mem points (pr "hasOtherPoint" missing),
    diagnose [str "ViewHasMul", str "from", str "Ring"] view,
    std.mem view (pr "hasMagma" (supplied "Ring.hasMul")).
}}.

(** The packed base of a relative interface supplies its own keys. *)

Section PackedBase.
Context (M : Magma) (U : IsMonoid M).
Minks.Resolve Monoid from (U).
Elpi Query minks.diagnose lp:{{
  sigma rows\
    diagnose [str "Monoid", str "from", trm {{ U }}] rows,
    std.forall rows (r\ r = pr _ (supplied _)),
    std.mem rows (pr "hasMagma" (supplied "M.hasMagma")),
    std.mem rows (pr "isUnitAt" (supplied "U.isUnitAt")).
}}.
End PackedBase.

Import Overlap.

(** The dependent last field uses the selected middle witness.
    A repeated path to that witness does not introduce ambiguity. *)

Section Relative.
Context (X Y : Type) (ABX : HasAB X) (B : HasB X)
  (CX : @HasC X (HasAB_middle ABX)) (AY : HasA Y).
Minks.Resolve (HasABC X) from (ABX) using last (CX).
Minks.Resolve (HasABC X) from (ABX) using middle (B).
Minks.Resolve (HasAB X) using first (AY).
Elpi Query minks.diagnose lp:{{
  sigma full same conflict wrong middle abc ab\
    coq.mk-app {coq.env.global {coq.locate "HasAB_middle"} } [{{ X }}, {{ ABX }}] middle,
    coq.mk-app {coq.env.global {coq.locate "HasABC"} } [{{ X }}] abc,
    coq.mk-app {coq.env.global {coq.locate "HasAB"} } [{{ X }}] ab,
    diagnose [str "ABC", str "from", trm {{ ABX }},
      str "using", str "last", trm {{ CX }}] full,
    std.forall full (r\ r = pr _ (supplied _)),
    std.mem full (pr "carrier" (supplied "X")),
    diagnose [trm abc, str "from", trm {{ ABX }},
      str "using", str "middle", trm middle] same,
    std.mem same (pr "middle" (supplied _)),
    diagnose [trm abc, str "from", trm {{ ABX }},
      str "using", str "middle", trm {{ B }}] conflict,
    std.mem conflict (pr "middle" (ambiguous ["ABX.middle", "B"])),
    std.mem conflict (pr "last" (blocked ["middle"])),
    std.mem conflict (pr "first" (supplied _)),
    diagnose [trm ab, str "using", str "first", trm {{ AY }}] wrong,
    std.mem wrong (pr "first" (incompatible ["AY"])).
}}.
End Relative.

(** An unresolved requirement must never serve as its own instance.
    Checking a complete signature does not declare a packed value. *)

Section Native.
Context (X : Type) (B : HasB X).
Timeout 3 Fail Definition before : HasA X := _.
Minks.Resolve (HasAB X) using middle auto using first auto.
Elpi Query minks.diagnose lp:{{
  sigma rows ab\
    coq.mk-app {coq.env.global {coq.locate "HasAB"} } [{{ X }}] ab,
    diagnose [trm ab, str "using", str "first", str "auto",
      str "using", str "middle", str "auto"] rows,
    std.mem rows (pr "middle" (supplied "instance B")),
    std.mem rows (pr "first" missing).
}}.
Timeout 3 Fail Definition after : HasA X := _.
End Native.

(** Even all the fields together do not turn an unconstrained hole
    into an implicit request for a new packed value. *)

Section NoPacking.
Context (X : Type) (A : HasA X) (B : HasB X).
Fail Definition no_pack_before : AB := _.
Minks.Resolve AB using Overlap.carrier (X) using first auto using middle auto.
Fail Definition no_pack_after : AB := _.
End NoPacking.
