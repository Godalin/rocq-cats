From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Context.LiftIsomorphism
  DTT.Sigma.

(** * Changing the First Presentation of a Sum

    Fix two first extensions over one base and a supplied isomorphism between
    them over that base. Invertible lifting transports the second extension;
    no new universal-property argument or type-code equality is required. *)

(** * 改变和的首呈现

    固定同一基底上的两个首扩张及其基底上的给定同构。可逆提升运输第二扩张，
    无需新的泛性质论证或类型代码相等。 *)

Section FirstPresentation.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ : C} {A A' S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B) (k : Hom (Γ ▹[T] A') (Γ ▹[T] A))
  (Hk : is_iso k) (Hbase : context_proj T A ∘ k ≈ context_proj T A').
Let j := context_lift_inv T k Hk B.

(** The inverse first-presentation map is also over the base. *)

(** 逆首呈现映射同样位于基底之上。 *)

Local Lemma first_inverse_base
  : context_proj T A' ∘ Hk.1 ≈ context_proj T A.
Proof. rewrite <- Hbase, comp_assoc, (snd Hk.2), comp_id_r. reflexivity. Qed.

(** Keep the result extension and transport only the double extension. *)

(** 保留结果扩张，只运输双重扩张。 *)

Definition sigma_first_iso
  : (Γ ▹[T] S) ≅ (Γ ▹[T] A' ▹[T] B[k]Ty[T])
  := iso_trans HS.1 (iso_symm (k^+[T, B]; context_lift_is_iso T k Hk B)).

(** This comparison lies over the original context. *)

(** 此比较位于原上下文之上。 *)

Theorem sigma_first_base
  : (context_proj T A' ∘ context_proj T B[k]Ty[T]) ∘ sigma_first_iso.1
      ≈ context_proj T S.
Proof.
  change ((context_proj T A' ∘ context_proj T B[k]Ty[T]) ∘ (j ∘ HS.1.1)
    ≈ context_proj T S).
  rewrite comp_assoc, <- (comp_assoc (context_proj T B[k]Ty[T]) j HS.1.1).
  unfold j. rewrite (context_lift_inv_proj T k Hk B).
  rewrite !comp_assoc, <- (comp_assoc (context_proj T A') Hk.1
    (context_proj T B ∘ HS.1.1)), first_inverse_base, <- comp_assoc.
  exact HS.2.
Qed.

(** A change of first presentation gives a new fixed candidate. *)

(** 更换首呈现给出新的固定候选。 *)

Definition sigma_type_first_iso : is_sigma_type T A' S B[k]Ty[T]
  := (sigma_first_iso; sigma_first_base).

(** Lifting back recovers the original comparison. *)

(** 提升回去恢复原比较。 *)

Theorem sigma_first_square : k^+[T, B] ∘ sigma_first_iso.1 ≈ HS.1.1.
Proof.
  change (k^+[T, B] ∘ (j ∘ HS.1.1) ≈ HS.1.1).
  unfold j. rewrite <- comp_assoc, context_lift_inv_r, comp_id_l. reflexivity.
Qed.

(** Universal pairs compare through the given first-presentation map. *)

(** 泛配对通过给定首呈现映射比较。 *)

Theorem sigma_first_pair {Θ : C} (h : Hom Θ (Γ ▹[T] A'))
    (t : Tm T Θ B[k]Ty[T][h]Ty[T])
  : sigma_pair_arrow T sigma_type_first_iso h t ≈
      sigma_pair_arrow T HS (k ∘ h) (ty_sub_comp T k h B ▸[T] t).
Proof.
  change ((HS.1.2.1 ∘ k^+[T, B]) ∘ ⟨h; t⟩[T, B[k]Ty[T]]
    ≈ HS.1.2.1 ∘ ⟨k ∘ h; ty_sub_comp T k h B ▸[T] t⟩[T, B]).
  rewrite comp_assoc. apply comp_l. apply context_lift_pair.
Qed.

End FirstPresentation.


(** ** Conversion of All Three Supplied Types

    First and result comparisons point from the new type to the old type;
    the second comparison points from the reindexed old fiber to the new one.
    All equality witnesses remain supplied data. *)

(** ** 三个给定类型的转换

    首类型与结果类型的比较从新类型指向旧类型，第二类型比较从重索引后的旧纤维
    指向新纤维。所有相等见证均保留为给定数据。 *)

Section SigmaConversion.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ : C} {A A' S R : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B) (eA : A' ≈S A) (eS : R ≈S S)
  {D : Ty T (Γ ▹[T] A')} (d : B[eA^Ext[T]]Ty[T] ≈S D).
Let k := eA^Ext[T].
Let Hk := context_conv_is_iso T eA.
Let first := sigma_type_first_iso T HS k Hk (context_conv_proj T eA).

(** Compose the three specified comparison isomorphisms. *)

(** 复合三个指定比较同构。 *)

Definition sigma_conversion_iso : (Γ ▹[T] R) ≅ (Γ ▹[T] A' ▹[T] D)
  := iso_trans (context_conv_iso T eS) (iso_trans first.1 (context_conv_iso T d)).

(** The composed comparison remains over the original base. *)

(** 复合比较仍位于原基底之上。 *)

Theorem sigma_conversion_base
  : (context_proj T A' ∘ context_proj T D) ∘ sigma_conversion_iso.1 ≈ context_proj T R.
Proof.
  change ((context_proj T A' ∘ context_proj T D) ∘ ((d^Ext[T] ∘ first.1.1) ∘ eS^Ext[T])
    ≈ context_proj T R).
  transitivity ((context_proj T A' ∘ context_proj T B[k]Ty[T]) ∘ (first.1.1 ∘ eS^Ext[T])).
  - rewrite !comp_assoc. apply comp_l.
    rewrite <- (comp_assoc (context_proj T D) d^Ext[T]), context_conv_proj. reflexivity.
  - rewrite <- comp_assoc, first.2. apply context_conv_proj.
Qed.

(** The resulting candidate uses exactly the three supplied converted types. *)

(** 所得候选恰使用三个给定转换类型。 *)

Definition sigma_type_conv : is_sigma_type T A' R D
  := (sigma_conversion_iso; sigma_conversion_base).

(** The forward square retains the given first lift and both conversions. *)

(** 正向方形保留给定首提升及两个转换。 *)

Theorem sigma_conversion_square
  : (k^+[T, B] ∘ (symmetry d)^Ext[T]) ∘ sigma_conversion_iso.1
      ≈ HS.1.1 ∘ eS^Ext[T].
Proof.
  change ((k^+[T, B] ∘ (symmetry d)^Ext[T]) ∘ ((d^Ext[T] ∘ first.1.1) ∘ eS^Ext[T])
    ≈ HS.1.1 ∘ eS^Ext[T]).
  rewrite !comp_assoc.
  transitivity (k^+[T, B] ∘ (id ∘ (first.1.1 ∘ eS^Ext[T]))).
  - apply comp_l. transitivity (((symmetry d)^Ext[T] ∘ d^Ext[T]) ∘ (first.1.1 ∘ eS^Ext[T])).
    + symmetry. apply comp_assoc.
    + apply comp_r. apply context_conv_inv.
  - rewrite comp_id_l. transitivity ((k^+[T, B] ∘ first.1.1) ∘ eS^Ext[T]).
    + symmetry. apply comp_assoc.
    + apply comp_r. exact (sigma_first_square T HS k Hk).
Qed.

(** The inverse square keeps the same chosen inverse paths. *)

(** 逆方形保留相同的选定逆路径。 *)

Definition sigma_conversion_inverse_square
  : eS^Ext[T] ∘ sigma_conversion_iso.2.1 ≈ HS.1.2.1 ∘ (k^+[T, B] ∘ (symmetry d)^Ext[T])
  := symmetry (iso_square_inv sigma_conversion_iso HS.1 eS^Ext[T]
      (k^+[T, B] ∘ (symmetry d)^Ext[T]) (symmetry sigma_conversion_square)).

(** Universal pairing commutes with conversion. The second term carries its
    supplied fiber conversion and the original composition boundary. *)

(** 泛配对与转换交换；第二项保留给定纤维转换及原复合边界。 *)

Theorem sigma_type_conv_pair {Θ : C} (h : Hom Θ (Γ ▹[T] A'))
    (t : Tm T Θ D[h]Ty[T])
  : eS^Ext[T] ∘ sigma_pair_arrow T sigma_type_conv h t ≈
      sigma_pair_arrow T HS (k ∘ h)
        (ty_sub_comp T k h B ▸[T] ((symmetry d)[h]Eq[T] ▸[T] t)).
Proof.
  unfold sigma_pair_arrow.
  change (eS^Ext[T] ∘ (sigma_conversion_iso.2.1 ∘ ⟨h; t⟩[T, D]) ≈
    HS.1.2.1 ∘ ⟨k ∘ h; ty_sub_comp T k h B ▸[T]
      ((symmetry d)[h]Eq[T] ▸[T] t)⟩[T, B]).
  rewrite <- comp_assoc, sigma_conversion_inverse_square, !comp_assoc.
  apply comp_l.
  transitivity (k^+[T, B] ∘ ⟨h; (symmetry d)[h]Eq[T] ▸[T] t⟩[T, B[k]Ty[T]]).
  - apply comp_l. exact (context_conv_pair T (symmetry d) h t).
  - apply context_lift_pair.
Qed.

End SigmaConversion.
