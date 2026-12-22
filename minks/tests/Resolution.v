From Minks Require Import all.
From MinksExamples Require Import Algebra.
From MinksTests Require Import ComponentInference.

(** Renames preserve keys. A projection for zero cannot by itself
    settle the choice of one. Its dependent law stays blocked. *)

Minks.Resolve Ring from Rng.
Minks.Resolve ViewHasMul from Ring.
Fail Minks.Resolve HasPoint from Group.
Fail Minks.Resolve Monoid from Group using hasNeg (tt).

Elpi Query minks.diagnose lp:{{
  sigma ring points view\
    diagnose [str "Ring", str "from", str "Rng"] [ring] [],
    residual ring ["hasOne", "isUnitAt"],
    std.mem ring (pr "hasOne" (other-key "hasZero")),
    std.mem ring (pr "isUnitAt" (blocked ["hasOne"])),
    std.mem ring (pr "hasZero" (supplied "Rng.hasZero")),
    diagnose [str "TwoPoints", str "from", str "PointedSetC"] [points] [],
    std.mem points (pr "hasOtherPoint" (other-key "hasPoint")),
    diagnose [str "ViewHasMul", str "from", str "Ring"] [view] [],
    std.mem view (pr "hasMagma" (supplied "Ring.hasMul")).
}}.

(** Rocq can reuse the first point in a cast. The structural check
    requires an explicit selection to give it the second role. *)

Section Reuse.
Context (P : PointedSetC).
Minks.Resolve TwoPoints from (P).
Minks.Resolve TwoPoints from (P) using hasOtherPoint (PointedSetC_hasPoint P).
Elpi Query minks.diagnose lp:{{
  sigma target partial full point values lines\
    argument-term (str "TwoPoints") target,
    diagnose [trm target, str "from", trm {{ P }}] [partial] values,
    residual partial ["hasOtherPoint"],
    native target values lines,
    std.mem lines "  hasOtherPoint <- PointedSetC_hasPoint P",
    coq.mk-app {coq.env.global {coq.locate "PointedSetC_hasPoint"} } [{{ P }}] point,
    diagnose [trm target, str "from", trm {{ P }},
      str "using", str "hasOtherPoint", trm point] [full] _,
    residual full [].
}}.
End Reuse.

(** The packed base of a relative interface supplies its own keys. *)

Section PackedBase.
Context (M : Magma) (U : IsMonoid M).
Minks.Resolve Monoid from (U).
Elpi Query minks.diagnose lp:{{
  sigma rows\
    diagnose [str "Monoid", str "from", trm {{ U }}] [rows] _,
    residual rows [],
    std.mem rows (pr "hasMagma" (supplied "M.hasMagma")),
    std.mem rows (pr "isUnitAt" (supplied "U.isUnitAt")).
}}.
End PackedBase.

Import Overlap.

(** An explicit selection overrides source projections. A bad index
    remains visible even if a suitable instance is in scope. *)

Section Relative.
Context (X Y : Type) (ABX : HasAB X) (B : HasB X)
  (CX : @HasC X (HasAB_middle ABX)) (AY : HasA Y).
Minks.Resolve (HasABC X) from (ABX) using middle (B).
Minks.Resolve (HasAB X) from (ABX) using first (AY).
Fail Minks.Resolve (HasAB X) using middle (B) using middle (B).
Elpi Query minks.diagnose lp:{{
  sigma full same pinned wrong abc ab\
    coq.mk-app {coq.env.global {coq.locate "HasABC"} } [{{ X }}] abc,
    coq.mk-app {coq.env.global {coq.locate "HasAB"} } [{{ X }}] ab,
    diagnose [str "ABC", str "from", trm {{ ABX }}] [full] _,
    residual full [],
    std.mem full (pr "carrier" (supplied "X")),
    std.mem full (pr "last" (supplied "instance CX")),
    diagnose [trm abc, str "from", trm {{ ABX }}, trm {{ ABX }}] [same] _,
    residual same [],
    diagnose [trm abc, str "from", trm {{ ABX }},
      str "using", str "middle", trm {{ B }}] [pinned] _,
    std.mem pinned (pr "middle" (supplied "B")),
    residual pinned ["last"],
    diagnose [trm ab, str "from", trm {{ ABX }},
      str "using", str "first", trm {{ AY }}] [wrong] _,
    std.mem wrong (pr "first" (incompatible ["AY"])).
}}.
End Relative.

(** A class query needs no source. Neither a missing requirement nor
    a hypothetical source may solve the actual instance goal. *)

Section Native.
Context (X : Type) (B : HasB X).
Timeout 3 Fail Definition before : HasA X := _.
Minks.Resolve (HasAB X).
Minks.Resolve (HasAB X) from (HasAB X).
Elpi Query minks.diagnose lp:{{
  sigma ab partial full values\
    coq.mk-app {coq.env.global {coq.locate "HasAB"} } [{{ X }}] ab,
    diagnose [trm ab] [partial] [],
    std.mem partial (pr "middle" (supplied "instance B")),
    std.mem partial (pr "first" missing),
    diagnose [trm ab, str "from", trm ab] [full] values,
    residual full [],
    native ab values ["Native instance: unavailable"].
}}.
Timeout 3 Fail Definition after : HasA X := _.
End Native.

(** Coverage alone never starts a search for an unknown pack. *)

Section NoPacking.
Context (X : Type) (A : HasA X) (B : HasB X).
Fail Definition no_pack_before : AB := _.
Minks.Resolve AB using Overlap.carrier (X).
Fail Definition no_pack_after : AB := _.
End NoPacking.

(** The last field rules out L's middle in either source order.
    Without it both assignments survive. Native search picks one. *)

Section DependentChoice.
Context (X : Type) (L : HasAB X) (R : HasBC X).
Minks.Resolve (HasABC X) from (L) (R).
Minks.Resolve (HasAB X) from (L) (R).
Minks.Resolve (HasAB X) from (L) (R) using middle (HasBC_middle R).
Elpi Query minks.diagnose lp:{{
  sigma abc ab forward backward left right result\
    coq.mk-app {coq.env.global {coq.locate "HasABC"} } [{{ X }}] abc,
    coq.mk-app {coq.env.global {coq.locate "HasAB"} } [{{ X }}] ab,
    diagnose [trm abc, str "from", trm {{ L }}, trm {{ R }}] [forward] _,
    diagnose [trm abc, str "from", trm {{ R }}, trm {{ L }}] [backward] _,
    forward = backward, residual forward [],
    std.mem forward (pr "middle" (supplied "R.middle")),
    diagnose [trm ab, str "from", trm {{ L }}, trm {{ R }}] [left, right] _,
    std.mem left (pr "middle" (supplied "L.middle")),
    std.mem right (pr "middle" (supplied "R.middle")),
    native abc [] result,
    std.mem result "  middle <- HasBC_middle R",
    std.mem result "  first <- HasAB_first L",
    std.mem result "  last <- HasBC_last R".
}}.
End DependentChoice.

(** Both choices cover three of four requirements. They leave
    incomparable deficits. No combination supplies both laws. *)

Section Alternatives.
Import JointDependency.
Context (X : Type) (D : HasBCD X) (E : HasBCE X).
Minks.Resolve (HasBCDE X) from (D) (E).
Elpi Query minks.diagnose lp:{{
  sigma target left right\
    coq.mk-app {coq.env.global {coq.locate "HasBCDE"} } [{{ X }}] target,
    diagnose [trm target, str "from", trm {{ D }}, trm {{ E }}] [left, right] _,
    residual left ["jointE"], residual right ["jointD"],
    native target [] ["Native instance: unavailable"].
}}.
End Alternatives.

(** A repeated head has no automatic export constructor. Two selected
    roles still give a complete structural assignment. *)

Section ExplicitRoles.
Context (X : Type) (P Q : HasA X).
Minks.Resolve (Repeated.TwoChoices X)
  using Repeated.leftPoint (P) using Repeated.rightPoint (Q).
Timeout 3 Fail Definition no_automatic_choice : Repeated.TwoChoices X := _.
Elpi Query minks.diagnose lp:{{
  sigma target rows\
    coq.mk-app {coq.env.global {coq.locate "Repeated.TwoChoices"} } [{{ X }}] target,
    diagnose [trm target, str "using", str "Repeated.leftPoint", trm {{ P }},
      str "using", str "Repeated.rightPoint", trm {{ Q }}] [rows] [],
    residual rows [],
    native target [] ["Native instance: unavailable"].
}}.
End ExplicitRoles.

(** One command checks both the missing field and the cast. *)

Section NativeCast.
Context (M : Monoid).
Minks.Resolve Group from (M).
Fail Definition no_inverse : Group := M.
Elpi Query minks.diagnose lp:{{
  sigma target partial values\
    argument-term (str "Group") target,
    diagnose [trm target, str "from", trm {{ M }}] [partial] values,
    residual partial ["hasInverse"],
    native target values ["Native cast of M: unavailable"].
}}.
Context (I : HasInverse M).
Minks.Resolve Group from (M).
Example preserved_inverse : Group_hasInverse (M : Group) = I := eq_refl.
Elpi Query minks.diagnose lp:{{
  sigma target full result values\
    argument-term (str "Group") target,
    diagnose [trm target, str "from", trm {{ M }}] [full] values,
    residual full [],
    std.mem full (pr "hasInverse" (supplied "instance I")),
    native target values result,
    std.mem result "  hasInverse <- I".
}}.
End NativeCast.
