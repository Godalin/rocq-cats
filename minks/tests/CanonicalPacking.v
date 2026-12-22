From Minks Require Import all.
From MinksTests Require Import ComponentInference.

Set Universe Polymorphism.

(** Canonical packing from components, ancestors and overlapping layouts. *)

(** Section discharge preserves exact and fallback rules outside the
    native canonical table, including a generalized header. *)

Module Registration.
Import JointDependency.
Section WithParameter.
Context (T : Type).
Minks.Mixin Selected (X Y : Type) := { choose : X -> Y }.
Minks.Struct SelectedBC
  extends BC
  with  selectedAt : Selected [carrier, T].
End WithParameter.

Elpi Query minks.struct lp:{{
  coq.locate "SelectedBC_selectedAt" P,
  coq.locate "MakeSelectedBC" Default,
  coq.CS.db-for P cs-default [], not (minks.packing-for P none _),
  coq.locate "SelectedBC_left" L,
  coq.locate "BC_left" Ancestor,
  coq.locate "SelectedBCOfBC" Pack,
  not (minks.packing-for L none _),
  coq.locate "SelectedBC_carrier" Base,
  minks.packing-for Base none Default,
  coq.CS.db-for L (cs-gref Ancestor) [],
  minks.packing-for L (some Ancestor) Pack.
}}.

Example inherited (T : Type) (P : BC) (Q : Selected P T)
  : (P : SelectedBC T) = SelectedBCOfBC T P Q := eq_refl.

(** A projected parent selects its extension. A bare carrier
    selects the constructor, including after Section discharge. *)

Minks.Struct ExactBC (T : Type)
  extends BC
  with  anotherChoice : Selected [carrier, T].

Example exact_parent (T : Type) (P : BC) (Q : Selected P T)
  : (P : ExactBC T) = ExactBCOfBC T P Q := eq_refl.

Section BareCarrier.
Context (X T : Type) (B : HasB X) (C : HasC X) (Q : Selected X T).
Definition default_on_base : ExactBC T := X.
Example flat : (X : SelectedBC T) = MakeSelectedBC T X B C Q := eq_refl.
End BareCarrier.

(** A transparent alias must not force fresh component search when
    conversion can already recover a pack or a declared parent. *)

Definition as_type (P : SelectedBC bool) : Type := P.
Definition parent_type (P : BC) : Type := P.

Example preserve_source (F : unit -> SelectedBC bool)
  : (as_type (F tt) : SelectedBC bool) = F tt := eq_refl.
Example preserve_parent (F : unit -> BC) (Q : Selected (F tt) bool)
  : (parent_type (F tt) : SelectedBC bool) = SelectedBCOfBC bool (F tt) Q
  := eq_refl.

(** A local native entry for the same projection wins, even when an
    instance could complete the extension differently. *)

Section NativeChoice.
Local Set Warnings "+redundant-canonical-projection".
#[local] Canonical keep_constant (P : BC)
  : SelectedBC bool
  := SelectedBCOfBC bool P (Build_Selected P bool (fun _ => true)).

Context (P : BC) (Q : Selected P bool).
Example native_wins : (P : SelectedBC bool) = keep_constant P := eq_refl.
End NativeChoice.

Example restored (P : BC) (Q : Selected P bool)
  : (P : SelectedBC bool) = SelectedBCOfBC bool P Q := eq_refl.
End Registration.

(** The two parent views select different keys of the same class.
    Inferring the right parent must leave the default point unchanged. *)

Module KeyedParents.
Minks.Mixin HasPoint (A : Type) := { point : A }.
Minks.Struct Left over carrier : Type with lhs : HasPoint.
Minks.Struct Right over carrier : Type with rhs : HasPoint.
Minks.Struct Pair extends Left, Right.
Minks.Struct Child extends Pair.

(** Only the direct edge enters Rocq's table. The fallback still
    recovers the second point through the intermediate record. *)

Elpi Query minks.struct lp:{{
  coq.locate "PairToRight" Direct, coq.locate "ChildToRight" Indirect,
  sigma entries\ coq.CS.db entries,
  std.mem entries (cs-instance _ _ Direct),
  not (std.mem entries (cs-instance _ _ Indirect)).
}}.

Definition right_point {S : Right} (_ : S) := @point S (Right_rhs S).

Example direct (S : Pair) (x : S)
  : right_point x = @point S (Pair_rhs S) := eq_refl.
Example inherited (S : Child) (x : S)
  : right_point x = @point S (Child_rhs S) := eq_refl.
Example default_point (S : Pair)
  : (ltac:(typeclasses eauto) : HasPoint S) = Pair_lhs S := eq_refl.

(** [apply] poses a projection problem with a tactic metavariable. *)

Lemma right_refl {S : Right} : @point S (Right_rhs S) = @point S (Right_rhs S).
Proof. reflexivity. Qed.
Example inherited_apply (S : Child)
  : @point S (Child_rhs S) = @point S (Child_rhs S).
Proof. apply right_refl. Qed.
End KeyedParents.

(** Only the parent that preserves the primary base contributes a
    reverse projection pattern. The other packer stays explicit. *)

Module WholeParents.
Minks.Struct First over first : Type.
Minks.Struct Second over second : Type.
Minks.Struct Pair extends First, Second.
Elpi Query minks.struct lp:{{
  coq.locate "Pair_first" P, coq.locate "Pair_second" Q,
  coq.locate "First_first" A, coq.locate "Second_second" B,
  coq.locate "PairOfFirst" F, coq.locate "MakePair" D,
  minks.packing-for P (some A) F,
  not (minks.packing-for Q (some B) _),
  not (minks.forward (pr B Q) _),
  not (minks.packing-for Q none D).
}}.
Example right (s : Second)
  : Pair_second (PairOfSecond s nat) = Second_second s := eq_refl.

(** The second whole base still prevents a bare default after extension. *)

Minks.Struct PairCopy extends Pair.
Check PairCopyOfFirst.
Fail Check MakePair'.
Elpi Query minks.struct lp:{{
  coq.locate "PairCopy_first" P, coq.locate "First_first" A,
  coq.locate "PairCopyOfFirst" Pack,
  minks.packing-for P (some A) Pack, not (minks.packing-for P none _).
}}.
End WholeParents.

(** The two branches share their index and function. Cross-packing
    must preserve that function, even with a competing local witness. *)

Module Indexed.
Set Primitive Projections.
Minks.Mixin HasFn (X Y : Type) := { fn : X -> Y }.
Minks.Mixin HasLeft (X Y : Type)
  extends HasFn X Y
  := { left : X }.
Minks.Mixin HasRight (X Y : Type)
  extends HasFn X Y
  := { right : Y }.
Minks.Mixin HasExtra (X Y : Type)
  extends HasRight X Y
  := { extra : X }.

Section Shapes.
Context (Y : Type).
Minks.Struct Base
  over  domain : Type
  with  mapping : HasFn [domain, Y].
Minks.Struct Left
  extends Base
  with  hasLeft : HasLeft [domain, Y, mapping].
Minks.Struct Right
  extends Base
  with  hasRight : HasRight [domain, Y, mapping].
Minks.Struct Larger
  extends Right
  with  hasExtra : HasExtra [domain, Y, mapping, hasRight].
End Shapes.
End Indexed.

Module Alias := Indexed.
Module CrossPacking.
Import Alias.
Fail Check RightViaLeft.

Section Forward.
Context (Y : Type) (L : Left Y) (other : HasFn L Y).
Timeout 3 Fail Definition missing : Right Y := L.
Context (R : @HasRight L Y (Left_mapping Y L)).
Example selected
  : (L : Right Y) = MakeRight Y L (Left_mapping Y L) R
  := eq_refl.
Timeout 3 Fail Definition wrong_index : Right unit := L.

(** An explicit intermediate pack anchors the dependent second step. *)

Context (E : @HasExtra L Y (Left_mapping Y L) R).
Timeout 3 Fail Definition dependent : Larger Y := L.
Example staged
  : ((L : Right Y) : Larger Y) = MakeLarger Y L (Left_mapping Y L) R E
  := eq_refl.
End Forward.

Section Backward.
Context (Y : Type) (R : Right Y).
Timeout 3 Fail Definition missing_left : Left Y := R.
Context (L : @HasLeft R Y (Right_mapping Y R)).
Example reverse
  : (R : Left Y) = MakeLeft Y R (Right_mapping Y R) L
  := eq_refl.
End Backward.
End CrossPacking.

(** An unregistered projection can compute genuine evidence. Blocking
    every subgoal after reading a packed field loses this derivation. *)

Module Progress.
Import JointDependency.
Minks.Mixin Marked (X : Type)
  extends HasB X
  := { mark : X }.
Minks.Mixin CanMark (X : Type)
  extends HasB X
  := { witness : Marked X }.

(** Declaring another record must not move the shared fallback
    before this equal-priority instance. *)
#[local] Instance preferred (X : Type) (B : HasB X) : @Marked X B | 4
  := {| mark := @b X B |}.

Minks.Struct Labeled
  extends BC
  with  label : Marked.
Canonical via_evidence (M : BC) (P : CanMark M)
  : Labeled := LabeledOfBC M (@witness M _ P).
Minks.Struct Copy
  extends BC
  with  sameLabel : Marked
  exports BothLabels [carrier].

Section Override.
Context (M : BC) (P : CanMark M).
Definition searched : Marked M.
Proof. typeclasses eauto. Defined.
Example tied : (_ : Marked M) = preferred M (BC_left M) := eq_refl.
Example tied_search : searched = preferred M (BC_left M) := eq_refl.
End Override.

Section Evidence.
#[local] Remove Hints preferred : typeclass_instances.
Context (M : BC).
Timeout 3 Fail Definition absent : BothLabels M := _.
Context (P : CanMark M).
Definition selected : BothLabels M := _.
Example kept : BothLabels_sameLabel selected = @witness M _ P := eq_refl.
End Evidence.
End Progress.

(** An already registered projection must keep its own assembly cut
    even if unification inserts a reverse packer in between. *)

Module Delegation.
Import JointDependency.
Minks.Mixin Marked (X : Type)
  extends HasB X
  := { mark : X }.
Minks.Struct Labeled
  extends BC
  with  label : Marked
  exports IsMarked [BC].
Canonical via_interface (M : BC) (P : IsMarked M)
  : Labeled := LabeledOfIsMarked M P.
Section ThroughExport.
Context (M : BC).
Timeout 3 Fail Definition absent : Marked M := _.
Context (P : IsMarked M).
Definition available : Marked M := _.
Example exact_field : available = IsMarked_label P := eq_refl.
End ThroughExport.
End Delegation.

(** Rebuilding BCD just to read the left field of BC repeats the
    direct projection, unless the client has disabled that route. *)

Module DirectFields.
Import JointDependency.

Section Parent.
Context (P : BC).
Goal HasB P.
Proof.
  Fail Minks.Search.minks_progress BCD_left.
  Minks.Search.minks_project BC_left.
Qed.

#[local] Remove Hints BC_left : typeclass_instances.
Example through_child : HasB P.
Proof.
  Fail Minks.Search.minks_project BC_left.
  Minks.Search.minks_progress BCD_left.
Defined.
Example exact_parent : through_child = BC_left P := eq_refl.
End Parent.

(** Matching the projection can determine the missing index. *)

Section OpenIndex.
Context (P : BCD).
Example selected : { B : HasB P & @HasD P B (BCD_right P) }.
Proof.
  simple notypeclasses refine
    (existT (fun B => @HasD P B (BCD_right P)) _ _).
  2: { cbv beta. Minks.Search.minks_progress BCD_jointD. }
Defined.
Example exact_index : projT1 selected = BCD_left P := eq_refl.
End OpenIndex.

(** The same projection on a different pack is a distinct candidate. *)

Minks.Struct Fixed (X : Type)
  with  fixedB : HasB [X].
Minks.Struct Other
  over  base : Type
  with  otherB : HasB.
Section TwoSources.
Context (F G : Fixed unit).
#[local] Canonical redirect : Other := MakeOther unit (Fixed_fixedB unit G).
Example direct : HasB unit.
Proof. Minks.Search.minks_project Fixed_fixedB. Defined.
Example alternate : HasB unit.
Proof. Minks.Search.minks_progress Other_otherB. Defined.
Example from_first : direct = Fixed_fixedB unit F := eq_refl.
Example from_second : alternate = Fixed_fixedB unit G := eq_refl.
End TwoSources.
End DirectFields.

Module Diamond.
Import JointDependency.

(** Each parent supplies its own fixed B and C. *)

Section Left.
Context (P : BCD).
Timeout 3 Fail Definition missing : BCDE := P.
Context `{E : !HasE P}.
Definition left : BCDE := P.
Example exact_left : left = BCDEOfBCD P E := eq_refl.
End Left.

Section Right.
Context (P : BCE).
Timeout 3 Fail Definition missing_right : BCDE := P.
Context `{D : !HasD P}.
Definition right : BCDE := P.
Example exact_right : right = BCDEOfBCE P D := eq_refl.
End Right.

Section Compatible.
Context (X : Type) (B : HasB X) (C : HasC X)
  (D : @HasD X B C) (E : @HasE X B C).
Example same_child
  : @left (MakeBCD X B C D) E = @right (MakeBCE X B C E) D
  := eq_refl.
End Compatible.

Section FromInterface.
Context (P : BCD) `{R : !HasBCE P}.
Timeout 3 Fail Definition unrelated_inputs : BCDE := P.
End FromInterface.

Section InterfaceSource.
Context (X : Type) `{Q : !HasBCDE X}.
Let P : BCD := BCDOfHasBCD X (_ : HasBCD X).
Definition from_interface : BCDE := P.
Example from_interface_fields : from_interface = BCDEOfHasBCDE X Q := eq_refl.
End InterfaceSource.

(** Each ancestor has its own pattern, including the common base. *)

Section Chain.
Context (P : BC) `{D : !HasD P}.
Timeout 3 Fail Definition missing_last : BCDE := (P : BCD).
Context `{E : !HasE P}.
Definition from_base : BCDE := P.
Definition via_d : BCDE := (P : BCD).
Definition via_e : BCDE := (P : BCE).
Example diamond : via_d = via_e := eq_refl.
Example direct_path : from_base = via_e := eq_refl.
End Chain.

Section Competing.
Context (X : Type) (B0 B1 : HasB X) (C0 C1 : HasC X).
Section Shared.
Context `{D00 : !@HasD X B0 C0} `{E00 : !@HasE X B0 C0}
  `{D10 : !@HasD X B1 C0} `{E01 : !@HasE X B0 C1}.
Timeout 3 Definition resolved : BCDE := X.
Example selected_tuple : resolved = MakeBCDE X B0 C0 D00 E00 := eq_refl.
Example same_resolution : resolved = BCDEOfHasBCDE X (_ : HasBCDE X) := eq_refl.
End Shared.
Section Disjoint.
Context `{D00 : !@HasD X B0 C0} `{D11 : !@HasD X B1 C1}
  `{E01 : !@HasE X B0 C1} `{E10 : !@HasE X B1 C0}.
Definition left_view : HasBCD X := _.
Definition right_view : HasBCE X := _.
Timeout 3 Fail Definition joint_interface : HasBCDE X := _.
Timeout 3 Fail Definition joint_pack : BCDE := X.
End Disjoint.
End Competing.
End Diamond.

(** Native priority lets a local policy require a complete interface
    even when a single point could fill both fields. *)

Module DistinctKeys.
Import Repeated Overlap.
Section Selection.
#[local] Canonical two_from_class (X : Type) `{Q : !TwoChoices X}
  : Two := TwoOfTwoChoices X Q.
Context (X : Type) `{P : !HasA X}.
Timeout 3 Fail Definition no_duplicate : Two := X.
Context `{Q : !TwoChoices X}.
Definition both : Two := X.
Example keep_left : Two_leftPoint both = TwoChoices_leftPoint Q := eq_refl.
Example keep_right : Two_rightPoint both = TwoChoices_rightPoint Q := eq_refl.
End Selection.

(** Outside the local policy one witness can fill both roles. *)

Section OneWitness.
Context (X : Type) (P : HasA X).
Example ordinary : (X : Two) = MakeTwo X P P := eq_refl.
End OneWitness.
End DistinctKeys.

Module Recursive.
Import RecursiveAssembly.
Section Packing.
#[local] Instance product_choice {X : Type} `{S : !Choices X}
  : Choice (X * X) :=
  let x := @chosen X (Choices_choice S) in Build_Choice _ (x, x).
Context (X : Type).
Timeout 3 Fail Definition no_leaf : Pack := ((X * X) * (X * X))%type.
Context `{P : !Choice X}.
Definition nested : Pack := ((X * X) * (X * X))%type.
Example exact_leaf :
  let x := @chosen X P in
  @chosen _ (Pack_choice nested) = ((x, x), (x, x)) := eq_refl.

Section Overcut.
#[local] Hint Cut [_* MakeChoices _* MakeChoices] : typeclass_instances.
Timeout 3 Fail Definition blocked_nested : Pack := ((X * X) * (X * X))%type.
End Overcut.
End Packing.
End Recursive.

Module SelectedSource.
Import RecursiveAssembly.
Definition raw : Choice unit := Build_Choice unit tt.
#[local] Hint Mode Choices + : typeclass_instances.
#[local] Canonical candidate := MakePack unit raw.
Definition inferred_native : Choices unit := _.
Example native_selection : inferred_native = PackToChoices candidate := eq_refl.

#[local] Remove Hints Pack_choice PackToChoices : typeclass_instances.

(** Even without projection hints, a transparent alias for the carrier
    should reach the native canonical entry before any flat default. *)

Definition unit_alias := unit.
Example native_alias : (unit_alias : Pack) = candidate := eq_refl.

(** An alternative policy makes a concrete pack discoverable only through
    its selected carrier projection. Compare both outcomes on [unit]. *)

Ltac project_selected carrier project :=
  let index := eval cbn in carrier in
  lazymatch index with
  | Pack_carrier ?p => tryif has_evar p then fail else exact (project p)
  end.
#[local] Hint Extern 1 (Choice ?X) =>
  project_selected X Pack_choice : typeclass_instances.
#[local] Hint Extern 1 (Choices ?X) =>
  project_selected X PackToChoices : typeclass_instances.
Timeout 3 Fail Definition no_new_pack : Choices unit := _.
Timeout 3 Fail Definition no_new_field : Choice unit := _.

Section Known.
Context (p : Pack).
Definition known_group : Choices p := _.
Definition known_field : Choice p := _.
Example from_known : known_group = PackToChoices p := eq_refl.
Example from_known_field : known_field = Pack_choice p := eq_refl.
End Known.

(** An explicit parent view also gives a known source after reduction. *)
Minks.Struct SelectedPack
  extends Pack.
Definition through_parent (p : SelectedPack)
  : Choices (Pack_carrier (SelectedPackToPack p))
  := _.
Example from_parent (p : SelectedPack)
  : through_parent p = PackToChoices (SelectedPackToPack p)
  := eq_refl.
Timeout 3 Fail Definition unknown : {X : Type & Choices X}
  := existT Choices _ _.

End SelectedSource.

From MinksExamples Require Import Algebra.

(** An exact parent anchors the first key. Search fills only the second. *)

Module Points.
Example reuse (P : PointedSetC)
  : TwoPoints_hasOtherPoint (P : TwoPoints) = PointedSetC_hasPoint P
  := eq_refl.
Example choose (P : PointedSetC) (Q : HasPoint P)
  : (P : TwoPoints) = TwoPointsOfPointedSetC P Q
  := eq_refl.
End Points.

Module SelectedMonoid.
Local Arguments GroupOfMonoid _ {_}.

Section WrongChoices.
Context (M : Monoid) `{R : !HasGroup M}.
Timeout 3 Fail Definition different_monoid : Group := M.
End WrongChoices.

Section RelativeEvidence.
Context (M : Monoid) `{R : !IsGroup M}.
Definition from_relative : Group := M.
Example stored_relative
  : Group_hasInverse from_relative = IsGroup_hasInverse R
  := eq_refl.
End RelativeEvidence.

Section SelectedParent.
Context (M : Monoid).

(** Keep the equivalence open while choosing the operation. Passing through
    Group would leave a missing inverse inside the equivalence index even
    though the operation itself reduces to the one from M. *)

Example open_index : { E : HasEquiv M & @HasMagma M E }.
Proof.
  simple notypeclasses refine (existT (fun E => @HasMagma M E) _ _).
  2: {
    cbv beta.
    Fail Minks.Search.minks_progress Group_hasMagma.
    exact (Monoid_hasMagma M).
  }
Defined.

Timeout 3 Fail Definition missing_atom : HasInverse M := _.
Timeout 3 Fail Definition missing_relative : IsGroup M := _.
Timeout 3 Fail Definition missing_group_interface : HasGroup M := _.
Timeout 3 Fail Definition missing_packed : Group := M.

Context `{I : !HasInverse M}.
Definition automatic : Group := M.
Definition named : Group := GroupOfMonoid M.
Definition explicit_choice (J : HasInverse M) : Group := @GroupOfMonoid M J.
Definition on_carrier : HasGroup M := _.
Example same_packing : automatic = named := eq_refl.
Example selected_inverse : Group_hasInverse automatic = I := eq_refl.
Example selected_component : HasGroup_hasInverse on_carrier = I := eq_refl.
Example alternate_inverse (J : HasInverse M)
  : Group_hasInverse (explicit_choice J) = J := eq_refl.
End SelectedParent.

(** Search terminates in both cases. Registering a concrete canonical pack
    still lets extraction select it from just the carrier. *)

Section ConcreteCandidate.
Context (model : unit -> HasGroup unit).
Timeout 3 Fail Definition bare_carrier : HasGroup unit := _.
#[local] Canonical unit_group := GroupOfHasGroup unit (model tt).
Definition inferred_on_unit : HasGroup unit := _.
Example extracted_candidate
  : inferred_on_unit = GroupToHasGroup unit_group := eq_refl.
End ConcreteCandidate.
End SelectedMonoid.

Module BareCarrier.
(** A default cannot recover a missing component by re-packing it. *)

Timeout 3 Fail Definition no_index : {A : Type & HasGroup A}
  := existT HasGroup _ _.
Timeout 3 Fail Definition no_ground_model : HasGroup unit := _.

Section Missing.
Context (A : Type).
Timeout 3 Fail Definition no_monoid : Monoid := A.
Timeout 3 Fail Definition no_group : Group := A.
Timeout 3 Fail Definition no_monoid_class : HasMonoid A := _.
Timeout 3 Fail Definition no_group_class : HasGroup A := _.
Timeout 3 Fail Definition no_point : HasPoint A := _.
Timeout 3 Fail Definition no_equiv : HasEquiv A := _.
Context `{H : !HasMonoid A}.
Definition from_monoid_interface : Monoid := A.
Example uses_monoid_interface
  : from_monoid_interface = MonoidOfHasMonoid A H
  := eq_refl.
Timeout 3 Fail Definition missing_inverse : HasGroup A := _.
Timeout 3 Fail Definition missing_pack : Group := A.
Context `{I : !HasInverse A}.
Definition completed : Group := A.
Definition assembled : HasGroup A := _.
Example exact_inverse : Group_hasInverse completed = I := eq_refl.
Example exact_view : completed = GroupOfHasGroup A assembled := eq_refl.
Example same_parent
  : GroupToMonoid completed = from_monoid_interface
  := eq_refl.
Context `{J : !HasInverse A}.
Definition other_completion : Group := A.
Example local_inverse : Group_hasInverse other_completion = J := eq_refl.
Example explicit_inverse
  : Group_hasInverse (GroupOfMonoid (MonoidOfHasMonoid A H) I) = I := eq_refl.
End Missing.

Section GivenInterface.
Context (A : Type) `{G : !HasGroup A}.
Definition from_group_class : Group := A.
Fail Definition cast_class_value : Group := G.
Example from_exact : from_group_class = GroupOfHasGroup A G := eq_refl.
Definition from_weaker_class : Monoid := A.
Example weaken_exact
  : Monoid_hasMagma from_weaker_class = HasGroup_hasMagma G
  := eq_refl.
End GivenInterface.

Section ExistingPack.
Context (G : Group).
Definition extracted : HasGroup G := _.
Example keep_extraction : extracted = GroupToHasGroup G := eq_refl.
Example keep_projection : (_ : HasInverse G) = Group_hasInverse G := eq_refl.
End ExistingPack.

Section MixedPackers.
Context (M : Monoid).
Timeout 3 Fail Definition no_relative : Group := M.
Context `{I : !HasInverse M}.
Definition from_parent : Group := M.
Example from_exact_inverse : Group_hasInverse from_parent = I := eq_refl.
End MixedPackers.
End BareCarrier.

Section AfterExperiments.
Context (M : Monoid) `{I : !HasInverse M}.
Definition inferred_interface : IsGroup M := _.
Example inferred_pack : (M : Group) = GroupOfMonoid M I := eq_refl.
End AfterExperiments.
