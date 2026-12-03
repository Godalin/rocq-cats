From Cats Require Export Cat.Image.
From Cats Require Import Cat.Core Cat.Morphism.

(** * Images of Given Split Factorizations

    Use the existing image candidate and specified Hom equality. No limits,
    regularity, chosen images or second inverse equation are required. *)

(** * 给定分裂分解的像

    使用已有像候选及指定 Hom 相等；无需极限、正规性、选定像或第二逆方程。 *)

(** A supplied left inverse makes an arrow monic by existing cancellation. *)

(** 给定左逆通过已有消去律使箭头为单态射。 *)

Lemma mono_of_left_inverse {C : Cat} {X Y : C}
  (i : Hom X Y) (r : Hom Y X) (E : r ∘ i ≈ id[X]) : is_mono i.
Proof.
  apply (mono_cancel_l i r). intros Z x y K.
  apply (@mono_id C X Z x y). rewrite <- E. exact K.
Qed.

(** Keep the given source factor [e]. For another subobject with its
    original factor [h], minimality keeps [h ∘ t] as its mediator. Only
    the specified equations are transported; no witnesses are identified. *)

(** 保留给定源因子 [e]。对带原分解因子 [h] 的其他子对象，最小性保留
    [h ∘ t] 为中介；仅运输指定方程，不等同见证。 *)

Definition split_factor_image {C : Cat} {A B I : C}
  (f : Hom A B) (e : Hom A I) (t : Hom I A) (E : e ∘ t ≈ id[I])
  (m : I ↣ B) (H : m ∘ e ≈ f) : is_image f m.
Proof.
  split.
  - exists e. symmetry. exact H.
  - intros s [h K]. exists (h ∘ t).
    change ((m : Hom I B) ≈ s ∘ (h ∘ t)).
    transitivity (m ∘ (e ∘ t)).
    + rewrite E, comp_id_r. reflexivity.
    + rewrite <- comp_assoc, H, K, comp_assoc. reflexivity.
Defined.
