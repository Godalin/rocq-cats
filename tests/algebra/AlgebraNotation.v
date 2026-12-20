From Cats Require Import
  Algebra.Group.Core.

(** * Inherited Algebra Notation

    Importing only the group core exposes multiplicative notation
    without opening its scope. Explicit delimiters work before a local open;
    every interpretation reads the complete object's stored evidence. *)

Fail Check (λ (G : Group) (x y : G), x ⋅ y).
Fail Check (λ (G : Group) (x : G), x⁻¹).
Fail Open Scope magma_scope.
Fail Open Scope monoid_scope.

Example delimited_product (M : Magma) (x y : M)
  : (x ⋅ y)%alg = @mul _ (Magma_hasMagma M) x y.
Proof. reflexivity. Qed.

Example default_numeral
  : 1 = S O.
Proof. reflexivity. Qed.

Module LocallyOpened.
Local Open Scope algebra_scope.

(** Multiplication and its sections already work at the weakest layer. *)

Example inherited_sections (M : Magma) (x y : M)
  : ((x ⋅−) y, (−⋅ y) x) = (x ⋅ y, x ⋅ y).
Proof. reflexivity. Qed.

(** Rewriting uses multiplication's instance and the inherited section
    instances, including composition of maps. No explicit [Proper] proof
    is supplied by these clients. *)

Example inherited_product_rewriting (M : Magma) (x x' y y' : M)
    (Hx : x ≈S x') (Hy : y ≈S y')
  : x ⋅ y ≈S x' ⋅ y'.
Proof. rewrite Hx, Hy. reflexivity. Qed.

Example inherited_left_section_rewriting (M : Magma) (x y z : M)
    (H : x ≈S y)
  : (x ⋅−) ∘r (z ⋅−) ≈f (y ⋅−) ∘r (z ⋅−).
Proof. intro t. rewrite H. reflexivity. Qed.

Example inherited_right_section_rewriting (M : Magma) (x y z : M)
    (H : x ≈S y)
  : (−⋅ x) ∘r (−⋅ z) ≈f (−⋅ y) ∘r (−⋅ z).
Proof. intro t. rewrite H. reflexivity. Qed.

Example left_associative_grammar (M : Magma) (x y z : M)
  : x ⋅ y ⋅ z = (x ⋅ y) ⋅ z.
Proof. reflexivity. Qed.

(** The stronger layers add only the unit and inverse interpretations. *)

Example inherited_unit (M : Monoid)
  : (1 : M) = @mul_unit _ _ (Monoid_hasUnit M).
Proof. reflexivity. Qed.

(** Unit laws infer their selected structure from the expression. *)

Example inferred_unit_laws (M : Monoid) (x : M)
  : 1 ⋅ x ⋅ 1 ≈S x.
Proof. rewrite mul_unit_l, mul_unit_r. reflexivity. Qed.

Example inherited_inverse (G : Group) (x : G)
  : x⁻¹ = @inv _ _ _ (Group_hasInv G) x.
Proof. reflexivity. Qed.

Example inverse_precedence (G : Group) (x y : G)
  : x ⋅ y⁻¹
    = @mul _ (Magma_hasMagma G) x (@inv _ _ _ (Group_hasInv G) y).
Proof. reflexivity. Qed.

Example explicit_natural_numeral
  : 1%nat = S O.
Proof. reflexivity. Qed.

End LocallyOpened.

Fail Check (λ (G : Group) (x y : G), x ⋅ y).
Fail Check (λ (G : Group) (x : G), x⁻¹).

(** All five forms remain available through the explicit delimiter. *)

Example delimited_group_forms (G : Group) (x y : G)
  : ((x ⋅ y)%alg, ((x ⋅−) y)%alg, ((−⋅ y) x)%alg,
      (1 : G)%alg, (x⁻¹)%alg) =
      (@mul _ (Magma_hasMagma G) x y, @mul _ (Magma_hasMagma G) x y,
        @mul _ (Magma_hasMagma G) x y, @mul_unit _ _ (Monoid_hasUnit G),
        @inv _ _ _ (Group_hasInv G) x).
Proof. reflexivity. Qed.

From Cats Require Import Algebra.Group.Abelian.

(** Addition requires a commutative operation. Zero also requires
    associativity and a unit for that operation. *)

Section AdditiveReading.
Local Open Scope additive_scope.
Context {S : SetC} `{M : !HasMagma S} (x y : S).

Fail Definition sum_without_commutativity := x + y.

Section Commutative.
Context `{C : !@IsCommMagma S M}.

Example sum_only
  : x + y = @mul S M x y
  := eq_refl.

Example sum_comm
  : x + y ≈S y + x.
Proof. rewrite mul_comm. reflexivity. Qed.

(** A second operation lacks the witness required for addition. *)

Context `{N : !HasMagma S}.

Example selected_sum
  : x + y = @mul S M x y
  := eq_refl.

End Commutative.

Context `{U : !@HasUnit S M}.

Fail Definition zero_from_unit : S := 0.

Context `{I : !@HasInv S M U}.

Fail Definition neg_without_assoc := - x.

Context `{H : !@IsSemigroup S M}.

Fail Definition zero_without_commutativity : S := 0.
Fail Definition neg_without_commutativity := - x.

Context `{C : !@IsCommMagma S M}.

Example selected_inverse
  : - x = @inv S M U I x
  := eq_refl.

Example rewrite_inverse (E : x ≈S y) : - x ≈S - y.
Proof. rewrite E. reflexivity. Qed.

End AdditiveReading.

(** Only the first of two monoid structures has a commutativity
    witness. Its operation and unit must be selected together. *)

Section CompetingUnits.
Local Open Scope additive_scope.
Context {S : SetC} `{M : !HasMagma S} `{U : !@HasUnit S M}
  `{H : !@IsSemigroup S M} `{C : !@IsCommMagma S M}.
Context `{N : !HasMagma S} `{V : !@HasUnit S N}
  `{K : !@IsSemigroup S N}.

Example selected_zero
  : (0 : S) = @mul_unit S M U
  := eq_refl.

Example selected_zero_l (x : S)
  : 0 + x ≈S x.
Proof. apply mul_unit_l. Qed.

End CompetingUnits.

Fail Definition group_sum (G : Group) (x y : G) := (x + y)%add.

Example additive_delimiter (G : Group)
    `{!IsCommMagma G} (x y : G)
  : (x + - y)%add = (x ⋅ y⁻¹)%alg
  := eq_refl.

Example natural_after_close : 0 = O := eq_refl.
