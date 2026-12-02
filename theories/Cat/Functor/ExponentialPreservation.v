From Cats Require Export
  Cat.Functor.ExponentialComparison.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Comparison
  Cat.Exponential.Transport.

(** * Recognizing Exponential Preservation

    The canonical comparison is invertible exactly when mapped evaluation,
    after the selected inverse product comparison, represents the target
    exponential. This criterion needs only binary products and exponentials;
    no terminal object or cartesian-preservation class is assumed. *)

(** * 识别指数保持性

    规范比较可逆，当且仅当求值的像在选定逆积比较之后表示目标指数。此判据
    只需要二元积与指数，不假设终对象或笛卡尔保持类。 *)

(** ** One Canonical Comparison

    Fix both product/exponential choices and binary-product preservation
    by a functor. Retain the supplied inverse or universal mediator in
    each direction of the criterion. *)

(** ** 一个规范比较

    固定两侧积与指数选择及函子的二元积保持性，在判据两个方向中分别保留给定
    的逆或泛中介。 *)

Section ExponentialPreservation.
Context {C D : Cat} (F : Fct C D).
Context `{PC : !HasProduct C} `{EC : !HasExponential PC}
    `{PD : !HasProduct D} `{ED : !HasExponential PD}.
Context (preserves : ∀ X Y : C,
    is_product (F X) (F Y) (F ((X × Y)%ob)) (fmap F π1) (fmap F π2)).
Context (X Y : C).

(** An inverse comparison gives the inverse evaluation equation. *)

(** 比较的逆给出逆向求值方程。 *)

Lemma exp_cmp_eval_inv (comparison : is_iso (exp_cmp F preserves X Y))
  : (fmap F eval ∘ preserved_product_inv F preserves ((Y ^ X)%ob) X) ∘
      (comparison.1 × id[F X]) ≈ eval[F X, F Y].
Proof.
  rewrite <- (exp_cmp_eval F preserves X Y), comp_assoc, <- cross_comp,
    (snd comparison.2), comp_id_l, cross_id, comp_id_r. reflexivity.
Qed.

(** Transport the chosen target universal property to the actual image
    through the supplied comparison inverse. Its mediator remains data. *)

(** 沿给定比较逆将所选目标泛性质运输到实际像，泛中介仍保留为数据。 *)

Definition exp_cmp_universal (comparison : is_iso (exp_cmp F preserves X Y))
  : @is_exp D PD (F X) (F Y) (F ((Y ^ X)%ob))
      (fmap F eval ∘ preserved_product_inv F preserves ((Y ^ X)%ob) X)
  := exp_apex_iso (@exp_universal D PD ED (F X) (F Y))
      (iso_symm (exp_cmp F preserves X Y; comparison)) _
      (exp_cmp_eval_inv comparison).

(** Compare an image universal property with the independently selected
    target exponential. General candidate uniqueness retains its inverse. *)

(** 将像泛性质与独立选定的目标指数比较；一般候选唯一性保留其逆。 *)

Definition exp_cmp_is_iso
    (image : @is_exp D PD (F X) (F Y) (F ((Y ^ X)%ob))
      (fmap F eval ∘ preserved_product_inv F preserves ((Y ^ X)%ob) X))
  : is_iso (exp_cmp F preserves X Y)
  := is_iso_equiv (exp_unique_map image (@exp_universal D PD ED (F X) (F Y)))
      (exp_unique image (@exp_universal D PD ED (F X) (F Y))).2.

(** Both directions are Type-valued and retain their computational
    witnesses; the equivalence does not compare law records. *)

(** 两个方向均取值于 Type 并保留可计算见证；该等价不比较定律记录。 *)

Definition exp_cmp_iso_iff
  : is_iso (exp_cmp F preserves X Y) ↔
      @is_exp D PD (F X) (F Y) (F ((Y ^ X)%ob))
        (fmap F eval ∘ preserved_product_inv F preserves ((Y ^ X)%ob) X)
  := (exp_cmp_universal, exp_cmp_is_iso).

End ExponentialPreservation.
