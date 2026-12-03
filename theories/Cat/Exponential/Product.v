From Cats Require Import
  Cat.Core
  Cat.Product.Transport
  Cat.Product.Core
  Cat.Exponential.Core.

(** * Products of Candidate Exponentials *)

(** * 候选指数的积 *)

(** ** Two Explicit Candidates

    Keep the argument fixed and supply just two exponential properties.
    Their product represents the product codomain without a global family
    of chosen exponentials. Every mediator retains both selected transposes. *)

(** ** 两个显式候选

    固定输入，只给定两个指数性质。它们的积表示积余域，无须全局选定指数族。
    每个中介保留两个选定转置。 *)

Section CandidateProduct.
Context {C : Cat} `{HP : !HasProduct C}.
Context {A U V E F : Ob C}.
Context {evU : Hom (E × A) U} {evV : Hom (F × A) V}.
Context (HU : is_exp A U E evU) (HV : is_exp A V F evV).

(** Evaluate each function component against the same argument. *)

(** 用同一个实参对两个函数分量分别求值。 *)

Definition product_exp_eval : Hom ((E × F) × A) (U × V)
  := ⟨evU ∘ (π1 × id), evV ∘ (π2 × id)⟩.

(** Pair the two supplied transposes of the observed components. *)

(** 将观察到的两个分量分别用给定转置处理，再配对。 *)

Definition product_exp_curry {Z : Ob C} (f : Hom (Z × A) (U × V))
  : Hom Z (E × F)
  := ⟨(HU Z (π1 ∘ f)).1, (HV Z (π2 ∘ f)).1⟩.

(** The product equations and the original two evaluation equations give
    the evaluation law for the assembled mediator. *)

(** 积方程与原先两个求值方程给出装配中介的求值律。 *)

Lemma product_exp_beta {Z : Ob C} (f : Hom (Z × A) (U × V))
  : product_exp_eval ∘ (product_exp_curry f × id) ≈ f.
Proof.
  unfold product_exp_eval, product_exp_curry.
  apply (product_cone_ext product_universal).
  - rewrite <- comp_assoc, product_β1, comp_assoc, <- cross_comp,
      product_β1, comp_id_l. exact (this (HU Z (π1 ∘ f)).2).
  - rewrite <- comp_assoc, product_β2, comp_assoc, <- cross_comp,
      product_β2, comp_id_l. exact (this (HV Z (π2 ∘ f)).2).
Qed.

(** The original candidate uniqueness laws determine both projections. *)

(** 原候选唯一性定律确定两个投影。 *)

Lemma product_exp_unique {Z : Ob C} (f : Hom (Z × A) (U × V))
    (k : Hom Z (E × F)) (H : product_exp_eval ∘ (k × id) ≈ f)
  : k ≈ product_exp_curry f.
Proof.
  apply product_pair_unique. split.
  - apply (HU Z (π1 ∘ f)).2.
    rewrite <- H. unfold product_exp_eval.
    rewrite <- comp_assoc, product_β1, comp_assoc, <- cross_comp, comp_id_l.
    reflexivity.
  - apply (HV Z (π2 ∘ f)).2.
    rewrite <- H. unfold product_exp_eval.
    rewrite <- comp_assoc, product_β2, comp_assoc, <- cross_comp, comp_id_l.
    reflexivity.
Qed.

(** Package the same mediator and its two verified laws. *)

(** 装配同一中介及已验证的两条定律。 *)

Definition product_exp : is_exp A (U × V) (E × F) product_exp_eval.
Proof. intros Z f. exists (product_exp_curry f). split.
  - apply product_exp_beta.
  - intros k H. exact (product_exp_unique f k H).
Defined.
(** Respectfulness follows from uniqueness, with no extra caller field. *)

(** 保相等性由唯一性导出，不为调用者增加字段。 *)

Global Instance product_exp_curry_proper {Z : Ob C}
  : Proper (HomEq ==> HomEq) (@product_exp_curry Z).
Proof.
  intros f g H. apply product_exp_unique.
  rewrite product_exp_beta. exact H.
Qed.

(** Each observation recovers the originally selected transpose. *)

(** 每个观察恢复原先选定的转置。 *)

Lemma product_exp_curry_fst {Z : Ob C} (f : Hom (Z × A) (U × V))
  : π1 ∘ product_exp_curry f ≈ (HU Z (π1 ∘ f)).1.
Proof. apply product_β1. Qed.

(** The second observation uses the second independently supplied choice. *)

(** 第二个观察使用独立给定的第二选择。 *)

Lemma product_exp_curry_snd {Z : Ob C} (f : Hom (Z × A) (U × V))
  : π2 ∘ product_exp_curry f ≈ (HV Z (π2 ∘ f)).1.
Proof. apply product_β2. Qed.
End CandidateProduct.
