From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Import Algebra Linear.

Set Universe Polymorphism.

(** * Whole bases and flattened parents *)

(** The vector group is the only implicit base, including after extending
    a module. Reassembling its scalar field does not change the ring. *)

Check MakeLeftModule
  : ∀ (V : AbGroup) (R : Ring), HasScalarAction R V → LeftModule.
Check MakeModuleOn
  : ∀ (V : AbGroup) (R : Ring), HasScalarAction R V → ModuleOn V R.
Check LeftModule_scalars : LeftModule → Ring.
Fail Check LeftModuleToRing.
Timeout 5 Fail Definition implicit_ring (M : LeftModule) : Ring := M.
Timeout 5 Fail Definition implicit_field (V : VectorSpace) : Ring := V.

Example vector_view (V : VectorSpace)
  : (V : AbGroup) = LeftModuleToAbGroup V
  := eq_refl.

Example field_ring (V : VectorSpace)
  : FieldToRing (ScalarField V) = LeftModule_scalars V
  := eq_refl.

Example field_round_trip (K : Field)
  : ScalarField (SelfSpace K) = K
  := eq_refl.

Example scale_mod_two
  : @scale _ _ (VectorSpace_hasScalarAction (SelfSpace ModTwo.F2))
      true false = false
  := eq_refl.

(** A registered structure can be stored intact or expanded. In the
    first case even a parameterized structure takes one constructor slot. *)

Module Endomaps.
Minks.Mixin HasMap (A B : Type) := { apply_map : A → B }.
Minks.Struct Map (A B : Type)
  with  mapping : HasMap [A, B].
Minks.Mixin IsIdem (A : Type) (f : Map A A)
  := { idem : ∀ x, let g := @apply_map _ _ (Map_mapping A A f) in
                   g (g x) = g x }.

Minks.Struct Idem (A : Type)
  over endomap : Map A A
  with  isIdem : IsIdem [A, endomap]
  exports IdemOn.
Minks.Struct FlatMap (A : Type)
  extends Map A A.

Check MakeIdem : ∀ A (f : Map A A), IsIdem A f → Idem A.
Check MakeFlatMap : ∀ A, HasMap A A → FlatMap A.
Fail Check Idem_mapping.
Fail Check MapCarrier.
Example selected_map (A : Type) (f : Map A A) (h : IsIdem A f)
  : (MakeIdem A f h : Map A A) = f
  := eq_refl.

Example selected_law (A : Type) (x : Idem A)
  : IdemOfIdemOn A (IdemToMap A x) (IdemToIdemOn A x) = x
  := eq_refl.
Fail Minks.Struct HiddenClass (A : Type) over bad : HasMap A A.
Fail Minks.Struct HiddenParent (A : Type) extends HasMap A A.
Fail Minks.Struct DoubleView (A : Type)
  over whole : Map A A
  extends Map A A.
End Endomaps.

(** Repeated heads, different indices and identical types select by key.
    A relative interface cannot promote a secondary base by fixing the first. *)

Module Indexed.
Record Box (A : Type) := BoxOf { unbox : A }.
Minks.Mixin HasArrow (A B : Type) (x : Box A) (y : Box B)
  := { send : A → B }.

Minks.Struct Pair (A B : Type)
  over source : Box A, target : Box B
  with  arrow : HasArrow [A, B, source, target]
  exports FromSource [source], Whole [].

Fail Check BoxCarrier.
Check Pair_target : ∀ A B, Pair A B → Box B.
Check FromSource_target : ∀ A B (x : Box A), FromSource A B x → Box B.
Fail Definition secondary (A B : Type) (p : Pair A B) : Box B := p.
Fail Definition promoted (A B : Type) (x : Box A) (f : FromSource A B x)
  : Box B := f.

(** Expanding an export and explicitly naming the same two bases
    give compatible layouts, including the arrow's dependencies. *)

Minks.Struct Rebuilt (A B : Type)
  over source : Box A
  with  : FromSource [A, B, source].
Minks.Struct FromBoth (A B : Type)
  with  : Whole [A, B].
Minks.Struct Shared (A B : Type)
  extends Pair A B, Rebuilt A B, FromBoth A B.
Check MakeShared
  : ∀ A B (x : Box A) (y : Box B), HasArrow A B x y → Shared A B.

Minks.Struct Doubled
  over leftBox : Box nat, rightBox : Box nat.
Check MakeDoubled : Box nat → Box nat → Doubled.
Minks.Mixin HasChoice (b : Box nat) := { same : unbox nat b = 0 }.
Fail Minks.Struct Unclear extends Doubled with choice : HasChoice.
Minks.Struct Chosen extends Doubled
  with  rightBox as chosenBox,
        choice : HasChoice [chosenBox].
Check MakeChosen : Box nat → ∀ y : Box nat, HasChoice y → Chosen.
Example first (x y : Box nat) : (MakeDoubled x y : Box nat) = x := eq_refl.
Example second (x y : Box nat) : Doubled_rightBox (MakeDoubled x y) = y := eq_refl.
Fail Minks.Struct Duplicate over repeated : Box nat, repeated : Box nat.
Fail Minks.Struct WrongType over leftBox : Box bool.
Fail Minks.Struct DuplicateParent over leftBox : Box nat extends Doubled.
Minks.Mixin HasFlag := { flag : bool }.
Fail Minks.Struct DuplicateLocal
  over localKey : Box nat
  with  localKey : HasFlag.

(** Unrelated qualified keys do not share by spelling. *)
Module First.
Minks.Struct L over box : Box nat.
End First.
Module Second.
Minks.Struct R over box : Box nat.
End Second.
Fail Minks.Struct Collision extends First.L, Second.R.
Minks.Struct Renamed extends Second.R with box as otherBox.
Fail Minks.Struct Retired extends First.L, Renamed.

(** The two universes remain independent. *)
Minks.Struct Sorts over domain : Type, codomain : Type.
Section StrictLevels.
Universes u v.
Constraint u < v.
Check MakeSorts@{u v} : Type@{u} → Type@{v} → Sorts@{u v}.
Check MakeSorts@{v u} : Type@{v} → Type@{u} → Sorts@{v u}.
End StrictLevels.

Section Generalize.
Context {T : Type}.
Minks.Struct Endpoints
  over start : Box T, finish : Box T.
End Generalize.
Check @MakeEndpoints : ∀ T, Box T → Box T → @Endpoints T.
End Indexed.

(** A second direct parent must not provide an indirect coercion to
    another base. Its explicit maps still compute in both directions. *)

Module Paths.
Record Source := FromNat { source_nat : nat }.
Record Target := FromBool { target_bool : bool }.
Minks.Struct Left over start : Source.
Minks.Struct Right over finish : Target.
Minks.Struct Both extends Left, Right.
Minks.Struct More over extra : Source extends Right.
Check BothToRight : Both → Right.
Check BothOfRight : Right → Source → Both.
Check MoreToRight : More → Right.
Fail Definition through_right (b : Both) : Target := b.
Fail Definition through_extra (b : More) : Target := b.
Example right_kept (r : Right) (s : Source)
  : BothToRight (BothOfRight r s) = r
  := eq_refl.
Minks.Struct Again extends Both, Left.
Check MakeAgain : Source → Target → Again.
Fail Definition through_again (x : Again) : Target := x.
End Paths.

(** Function bases retain their domain and codomain under a binder.
    The primary projection supplies the function coercion. *)

Module FunctionBases.
Minks.Mixin IsInhabited (A : Type) (P : A → Type)
  := { witness : { x : A & P x } }.

Minks.Struct Family (A : Type)
  over  member : (A → Type)
  with  inhabited : IsInhabited [A, member]
  exports OnPredicate.

Minks.Inspect Family.
Minks.Inspect OnPredicate.

Example membership (A : Type) (P : A → Type)
    (H : IsInhabited A P) (x : A)
  : MakeFamily A P H x = P x
  := eq_refl.

Example minimal (A : Type) (F : ViewMember A) (x : A)
  : F x = ViewMember_member A F x
  := eq_refl.

Minks.Struct Both (A : Type)
  over  first : (let T := A in T → Type)
  extends Family A.

Example first_only (A : Type) (B : Both A) (x : A)
  : B x = Both_first A B x
  := eq_refl.
Fail Definition secondary (A : Type) (B : Both A) (x : A)
  : B x = Both_member A B x
  := eq_refl.

Minks.Struct SectionOf (A : Type) (B : A → Type)
  over  atPoint : (∀ x : A, B x)
  exports WholeSection [].

Example dependent (A : Type) (B : A → Type)
    (s : WholeSection A B) (x : A)
  : s x = WholeSection_atPoint A B s x
  := eq_refl.

Fail Minks.Struct Hidden (A : Type) (P : A → Type)
  over  hidden : (IsInhabited A P).
Fail Minks.Struct HiddenLet (A : Type) (P : A → Type)
  over  hidden : (let T := IsInhabited A P in T).
Fail Minks.Struct NotAType (A : Type) (a : A)
  over  invalid : (a : A).
Fail Minks.Struct NotAParent (A : Type) extends (A → Type).
End FunctionBases.
