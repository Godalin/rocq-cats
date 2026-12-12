From Cats Require Export
  Cat.Comonad.Adjunction
  Cat.Monad.Kleisli.

Local Open Scope comonad_scope.

(** * The Co-Kleisli Category

    An arrow from [X] to [Y] observes a contextual input [W[Q] X].
    Reverse Kleisli composition on the opposite category to retain
    exactly the original hom-setoid and its computational witnesses. *)

(** * 余 Kleisli 范畴

    从 [X] 到 [Y] 的箭头观察带上下文的输入 [W[Q] X]。反转反范畴上的
    Kleisli 复合，保留原来的 Hom 广集及其可计算见证。 *)

Definition cokleisli_extend {C : Cat} (Q : Comonad C)
    {X Y : C} (f : Hom (W[Q] X) Y)
  : Hom (W[Q] X) (W[Q] Y)
  := @kleisli_extend (C^op) Q Y X f.

(** Extend the first observation before applying the second. *)

(** 先扩张第一个观察，再应用第二个观察。 *)

Definition cokleisli_comp {C : Cat} (Q : Comonad C)
    {X Y Z : C} (g : Hom (W[Q] Y) Z) (f : Hom (W[Q] X) Y)
  : Hom (W[Q] X) Z
  := @kleisli_comp (C^op) Q Z Y X f g.

Notation "g '∘CoK[' Q ']' f" := (cokleisli_comp Q g f)
  (at level 40, left associativity, format "g  ∘CoK[ Q ]  f")
  : comonad_scope.

(** ** Extension and Composition for a Fixed Comonad

    The counit acts as the identity. Composition duplicates the context
    before applying the first observation inside it. *)

(** ** 固定余 Monad 的扩张与复合

    余单位充当恒等。复合先复制上下文，再在其中应用第一个观察。 *)

Section CoKleisli.
Context {C : Cat} (Q : Comonad C).

Global Instance cokleisli_extend_proper {X Y : C}
  : Proper (HomEq ==> HomEq) (@cokleisli_extend C Q X Y).
Proof. exact (@kleisli_extend_proper (C^op) Q Y X). Qed.

Global Instance cokleisli_comp_proper {X Y Z : C}
  : Proper (HomEq ==> HomEq ==> HomEq) (@cokleisli_comp C Q X Y Z).
Proof.
  intros g g' Hg f f' Hf.
  exact (@kleisli_comp_proper (C^op) Q Z Y X f f' Hf g g' Hg).
Qed.

Lemma cokleisli_extend_comul {X Y : C} (f : Hom (W[Q] X) Y)
  : cokleisli_extend Q f ≈ fmap W[Q] f ∘ δ[Q] X.
Proof. reflexivity. Qed.

Lemma cokleisli_comp_id_l {X Y : C} (f : Hom (W[Q] X) Y)
  : ε[Q] Y ∘CoK[Q] f ≈ f.
Proof. exact (@kleisli_comp_id_r (C^op) Q Y X f). Qed.

Lemma cokleisli_comp_id_r {X Y : C} (f : Hom (W[Q] X) Y)
  : f ∘CoK[Q] ε[Q] X ≈ f.
Proof. exact (@kleisli_comp_id_l (C^op) Q Y X f). Qed.

Lemma cokleisli_comp_assoc {V X Y Z : C}
    (h : Hom (W[Q] Y) Z) (g : Hom (W[Q] X) Y) (f : Hom (W[Q] V) X)
  : (h ∘CoK[Q] g) ∘CoK[Q] f ≈ h ∘CoK[Q] (g ∘CoK[Q] f).
Proof.
  symmetry. exact (@kleisli_comp_assoc (C^op) Q Z Y X V f g h).
Qed.

(** The category and both functors reuse the opposite Kleisli construction.
    The double-opposite functors keep the public endpoints in [C]. *)

(** 范畴和两个函子复用取反后的 Kleisli 构造。双重取反函子使公开端点落在 [C]。 *)

Definition CokleisliCat : Cat := (KleisliCat Q)^op.

Definition CokleisliExtendF
  : Fct CokleisliCat C
  := FromDoubleOpF ∘F (KleisliExtendF Q)^opF.

Definition CokleisliPureF
  : Fct C CokleisliCat
  := (KleisliPureF Q)^opF ∘F ToDoubleOpF.

(** Extension is left adjoint to pure inclusion. *)

(** 扩张左伴随于纯箭头嵌入。 *)

Definition CokleisliAdj
  : CokleisliExtendF ⊣ CokleisliPureF
  := CompAdj (DoubleOpAdj C) (OpAdj (KleisliAdj Q)).

End CoKleisli.
