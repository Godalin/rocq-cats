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
  DTT.Context.Section
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Context.LiftIsomorphism
  DTT.Sigma
  DTT.SigmaConversion
  DTT.SigmaComparison
  DTT.SigmaSubstitution.

(** * Identity Reindexing of Fixed Sums

    Fix a candidate with chosen context extensions. Compare its identity
    reindexing with conversion along the specified identity-type boundaries;
    no native equality of substituted codes or witnesses is assumed. *)

(** * 固定和的恒等重索引

    固定带选定上下文扩张的候选。比较其恒等重索引与沿指定恒等类型边界的转换，
    不假设替换代码或见证原生相等。 *)

Section SigmaIdentity.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ : C} {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B).
Let k := (ty_sub_id T A)^Ext[T].

(** The second type has the actual identity lift as its boundary, not the
    converted first projection by native identification. *)

(** 第二类型以实际恒等提升为边界，不在原生意义下把它识别为首类型转换。 *)

Definition sigma_identity_boundary
  : B[k]Ty[T] ≈S B[id^+[T, A]]Ty[T]
  := symmetry (ty_sub_equiv T (context_lift_id T A) B).

(** Convert the original candidate to the exact types of identity reindexing. *)

(** 将原候选转换到恒等重索引的确切类型。 *)

Definition sigma_identity_candidate
  := sigma_type_conv T HS (ty_sub_id T A) (ty_sub_id T S) sigma_identity_boundary.
Let g := k^+[T, B] ∘ (symmetry sigma_identity_boundary)^Ext[T].
Let Hg := is_iso_comp (context_conv_is_iso T (symmetry sigma_identity_boundary))
  (context_lift_is_iso T k (context_conv_is_iso T (ty_sub_id T A)) B).

Local Lemma double_identity_boundary : g ≈ (id^+[T, A])^+[T, B].
Proof.
  transitivity (k^+[T, B] ∘ (ty_sub_equiv T (context_lift_id T A) B)^Ext[T]).
  - apply comp_l. apply context_conv_witness_independent.
  - symmetry. apply context_lift_equiv.
Qed.

(** Both forward comparisons agree by cancelling the same invertible
    double boundary in their existing comparison squares. *)

(** 在已有比较方形中消去同一可逆双重边界，得到两个正向比较相等。 *)

Theorem sigma_identity_forward
  : (sigma_type_sub T id HS).1.1 ≈ sigma_identity_candidate.1.1.
Proof.
  apply (iso_cancel_l (g; Hg)).
  transitivity (HS.1.1 ∘ (ty_sub_id T S)^Ext[T]).
  - transitivity ((id^+[T, A])^+[T, B] ∘ (sigma_type_sub T id HS).1.1).
    + apply comp_r. exact double_identity_boundary.
    + transitivity (HS.1.1 ∘ id^+[T, S]).
      * exact (snd (sigma_reindex_square T id HS)).
      * apply comp_l. apply context_lift_id.
  - symmetry. apply sigma_conversion_square.
Qed.

(** The stored inverses agree without equality of their inverse-law fields. *)

(** 所存逆相等，无需互逆定律字段相等。 *)

Theorem sigma_identity_inverse
  : (sigma_type_sub T id HS).1.2.1 ≈ sigma_identity_candidate.1.2.1.
Proof.
  apply (inverse_unique (sigma_type_sub T id HS).1.1).
  - exact (fst (sigma_type_sub T id HS).1.2.2).
  - unfold is_rinv_of.
    transitivity (sigma_identity_candidate.1.1 ∘ sigma_identity_candidate.1.2.1).
    + apply comp_r. exact sigma_identity_forward.
    + exact (snd sigma_identity_candidate.1.2.2).
Qed.

(** Universal pairing agrees after identity normalization, retaining the
    original second-term substitution boundary. *)

(** 恒等正规化后泛配对一致，保留原第二项替换边界。 *)

Theorem sigma_identity_pair {Θ : C}
    (h : Hom Θ (Γ ▹[T] A[id]Ty[T]))
    (b : Tm T Θ B[id^+[T, A]]Ty[T][h]Ty[T])
  : sigma_pair_arrow T (sigma_type_sub T id HS) h b
      ≈ sigma_pair_arrow T sigma_identity_candidate h b.
Proof. apply comp_r. exact sigma_identity_inverse. Qed.

(** Comparing the two normalized presentations acts as the identity on
    terms, not as native equality of the comparison's proof records. *)

(** 比较两个正规化呈现在项上作用为恒等，而非比较证明记录的原生相等。 *)

Theorem sigma_identity_term (t : Tm T Γ S[id]Ty[T])
  : sigma_compare_resp T (sigma_type_sub T id HS) sigma_identity_candidate t ≈S t.
Proof.
  transitivity ((t^Sec[T, S[id]Ty[T]])^Tm[T, S[id]Ty[T]]).
  - apply (func_proper (section_to_term_resp T S[id]Ty[T])).
    change (sigma_identity_candidate.1.2.1 ∘
      ((sigma_type_sub T id HS).1.1 ∘ (t^Sec[T, S[id]Ty[T]]).1)
      ≈ (t^Sec[T, S[id]Ty[T]]).1).
    transitivity (sigma_identity_candidate.1.2.1 ∘
      (sigma_identity_candidate.1.1 ∘ (t^Sec[T, S[id]Ty[T]]).1)).
    + apply comp_l. apply comp_r. exact sigma_identity_forward.
    + rewrite <- comp_assoc, (fst sigma_identity_candidate.1.2.2), comp_id_l. reflexivity.
  - apply term_section_β.
Qed.

End SigmaIdentity.
