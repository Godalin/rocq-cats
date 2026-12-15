From Cats Require Export
  Cat.Monoidal.Functor.
From Cats Require Import
  Cat.Isomorphism.

Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * Symmetric Premonoidal Categories

    Central exchange coherently swaps ordinary tensor positions. Its
    naturality uses one computation at a time and asserts no interchange
    of two effects. Involution supplies the inverse and derives naturality
    in the other variable, without storing either twice. *)

(** * 对称预幺半范畴

    中心交换相干地互换通常张量位置。其自然性每次只使用一个计算，不主张
    两个效应的交换律。对合性给出逆并导出另一变量的自然性。 *)

Reserved Notation "'σₚ[' X ';' Y ']'"
  (at level 0, format "σₚ[ X ;  Y ]").

Minks.Mixin HasTensorSym (C : Cat)
  extends HasBinoidal C
  :=
  { tensor_sym (X Y : C)
    : Hom (X ⊗ Y) (Y ⊗ X)
    where "'σₚ[' X ';' Y ']'" := (tensor_sym X Y)
      : monoidal_scope
  ; tensor_sym_central (X Y : C)
    : is_central σₚ[X; Y]
  ; tensor_sym_involutive (X Y : C)
    : σₚ[Y; X] ∘ σₚ[X; Y] ≈ id

  (** Store naturality in the left position; right naturality is derived. *)

  (** 保存左位置自然性；右位置自然性随后导出。 *)

  ; tensor_sym_natural_l {X X' : C}
      (Y : C) (f : Hom X X')
    : σₚ[X'; Y] ∘ (f ⊳ Y) ≈ (Y ⊲ f) ∘ σₚ[X; Y]
  }.

Arguments tensor_sym {_ _ _} _ _.

Notation "'σₚ[' X ';' Y ']'" := (tensor_sym X Y)
  (at level 0, format "σₚ[ X ;  Y ]")
  : monoidal_scope.

(** The selected exchange agrees with the selected associator. *)

(** 选定交换与选定结合子满足六边形。 *)

Minks.Mixin IsSymHexagon (C : Cat)
  extends HasTensorSym C, HasTensorAssoc C
  :=
  { tensor_sym_hexagon (X Y Z : C)
    : α[Y; Z; X] ∘ (σₚ[X; Y ⊗ Z] ∘ α[X; Y; Z])
      ≈ (Y ⊲ σₚ[X; Z]) ∘ (α[Y; X; Z] ∘ (σₚ[X; Y] ⊳ Z))
  }.

Arguments tensor_sym_hexagon {_ _ _ _ _} _ _ _.

(** The selected exchange agrees with the two selected unitors. *)

(** 选定交换与两个选定单位子相容。 *)

Minks.Mixin IsSymUnit (C : Cat)
  extends HasTensorSym C, HasTensorUnitors C
  :=
  { tensor_sym_unit (X : C)
    : λ[X] ∘ σₚ[X; 𝐈] ≈ ρ[X]
  }.

Arguments tensor_sym_unit {_ _ _ _ _} _.

(** Extend one premonoidal category by its chosen symmetric exchange. *)

(** 在一份预幺半范畴上加入选定的对称交换。 *)

Minks.Struct SymPremonoidalCat
  extends PremonoidalCat
  with  hasTensorSym : HasTensorSym,
        isSymHexagon : IsSymHexagon,
        isSymUnit : IsSymUnit
  exports HasSymPremonoidal [category].

(** Interchange makes the common tensor bifunctorial. The symmetric
    premonoidal parent supplies the exchange and its coherence laws. *)

(** 交换律使共享的张量成为双函子。对称预幺半父结构提供对称子及其相干律。 *)

Minks.Struct SymMonoidalCat
  extends MonoidalCat, SymPremonoidalCat
  exports HasSymMonoidal [category].


(** ** Derived Symmetry Laws

    Fix a symmetric exchange on the selected tensor. Derive the inverse
    and other-variable naturality, and recover the right action. *)

(** ** 导出的对称定律

    固定张量及其对称子，导出逆和另一变量的自然性，再恢复右作用。 *)

Section Derived.
Context {C : Cat} `{BC : !HasBinoidal C}
  `{S : !@HasTensorSym C BC}.

(** The chosen inverse of exchange is exchange in the opposite order. *)

(** 交换的选定逆就是反序交换。 *)

Definition TensorSymIso (X Y : C)
  : (X ⊗ Y) ≅ (Y ⊗ X)
  := (σₚ[X; Y]; (σₚ[Y; X];
    (tensor_sym_involutive X Y,
      tensor_sym_involutive Y X))).

(** Invert the left-variable square to obtain right-variable naturality. *)

(** 对左变量方块取逆，得到右变量自然性。 *)

Lemma tensor_sym_natural_r {Y Y' : C}
    (X : C) (g : Hom Y Y')
  : σₚ[X; Y'] ∘ (X ⊲ g) ≈ (g ⊳ X) ∘ σₚ[X; Y].
Proof.
  exact (iso_square_inv (TensorSymIso Y X)
    (TensorSymIso Y' X) (g ⊳ X) (X ⊲ g)
    (tensor_sym_natural_l X g)).
Qed.

(** Conjugation by exchange recovers right action from left action. *)

(** 沿交换共轭，从左作用恢复右作用。 *)

Lemma tensor_r_sym {X Y : C}
    (Z : C) (f : Hom X Y)
  : f ⊳ Z ≈ σₚ[Z; Y] ∘ ((Z ⊲ f) ∘ σₚ[X; Z]).
Proof.
  apply (iso_cancel_l (TensorSymIso Y Z)).
  rewrite <- !comp_assoc,
    (@tensor_sym_involutive C BC S Z Y), comp_id_l.
  exact (tensor_sym_natural_l Z f).
Qed.

End Derived.

(** ** Symmetric Monoidal Functors

    The symmetry square only uses the lax tensorator. Invertibility
    of the comparisons is supplied separately by the strong parent. *)

(** ** 对称幺半函子

    对称性方块只使用 lax 张量子。比较映射的可逆性由强幺半函子提供。 *)

Minks.Mixin PreservesTensorSym {C D : Cat}
    `{MC : HasSymMonoidal C} `{MD : HasSymMonoidal D}
    (F : Fct C D)
  extends @HasLaxMonoidalF C D _ _ F
  :=
  { fct_tensor_sym (X Y : C)
    : fmap F σₚ[X; Y] ∘ lax_tensorN hasLaxMonoidalF (X, Y)
      ≈ lax_tensorN hasLaxMonoidalF (Y, X) ∘ σₚ[F X; F Y]
  }.

(** The same tensorator participates in both coherence and symmetry. *)

(** 相干律和对称性使用同一个张量子。 *)

Minks.Struct SymMonoidalFct (C D : Cat)
    `{MC : HasSymMonoidal C} `{MD : HasSymMonoidal D}
  extends @MonoidalFct C D _ _
  with  preservesTensorSym
        : PreservesTensorSym [C, D, MC, MD, tensorFunctor, hasLaxMonoidalF].

Arguments SymMonoidalFctOfMonoidalFct {_ _ _ _} _ _.
Arguments SymMonoidalFctToMonoidalFct {_ _ _ _} _.
Arguments fct_tensor_sym {_ _ _ _} _ {_ _} _ _.
