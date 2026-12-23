From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats.Set.Category Require Import Representable.
From Cats Require Import
  DTT.CwF
  DTT.Context.Extension
  DTT.Context.Representation
  DTT.Sigma.

(** * Universal Pairs on Isomorphic Contexts

    Fix chosen context extensions. Transport their generic pairs using
    an explicitly supplied context isomorphism. Only the existing pair
    presheaf and isomorphism universal properties are used. *)

(** * 同构上下文上的泛配对

    固定选定上下文扩张，沿显式给定的上下文同构运输泛配对。
    只使用已有配对预层及同构的泛性质。 *)

Section ContextUniversalPairs.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T}.

(** An isomorphism into the chosen extension supplies a universal pair.
    Its mediator is inverse composition with the original chosen pairing. *)

(** 到选定扩张的同构给出泛配对；其中介是原选定配对与给定逆的复合。 *)

Definition context_iso_universal_element {Γ E : C} (A : Ty T Γ)
    (i : E ≅ (Γ ▹[T] A))
  : (context_unpair_resp T A E i.1) ⦂ Univ(ContextPairF T A).
Proof.
  pose (u := ((context_proj T A; context_var T A)
    : ContextPairS T A (Γ ▹[T] A))).
  pose (H := context_extension_universal_element T A u
    (context_extension_universal T A)).
  intros Δ v. pose (h := ⟨v.1; v.2⟩[T, A]).
  assert (Hh : is_unique (λ k, u[k]Pair[T, A] ≈S v) h).
  { destruct v as [σ t]. pose proof (H Δ (σ; t)).2 as K.
    unfold H, context_extension_universal_element in K.
    change (is_unique (λ k, u[k]Pair[T, A] ≈S (σ; t))
      (context_extension_universal T A Δ σ t).1).
    destruct (context_extension_universal T A Δ σ t) as [k Hk]. exact K. }
  exists (i.2.1 ∘ h). refine {|this := _
                               ; that := _
                               |}.
  - transitivity u[i.1 ∘ (i.2.1 ∘ h)]Pair[T, A].
    + symmetry. apply context_pair_sub_comp.
    + transitivity u[h]Pair[T, A].
      * apply context_pair_sub_proper.
        exact (this (iso_postcomp_universal i h)).
      * exact (this Hh).
  - intros k Hk. apply (fst (iso_move_l i k h)).
    apply (that Hh). transitivity (context_unpair_resp T A E i.1)[k]Pair[T, A].
    + apply context_pair_sub_comp.
    + exact Hk.
Defined.

(** A universal pair determines a comparison with the chosen extension.
    Read the existing universal-element isomorphism in the opposite category. *)

(** 泛配对确定与选定扩张的比较；在反范畴中读取已有泛元素同构。 *)

Definition context_iso_of_universal_element {Γ E : C} (A : Ty T Γ)
    (u : ContextPairS T A E) (Hu : u ⦂ Univ(ContextPairF T A))
  : (Γ ▹[T] A) ≅ E
  := (universal_element_iso (ContextPairF T A) Hu
      (context_extension_universal_element T A
        (context_proj T A; context_var T A) (context_extension_universal T A)))^opI.

(** The selected comparison carries the supplied generic pair to the
    chosen one; no equality of universal-property witnesses is required. *)

(** 选定比较把给定泛配对带到选定泛配对；无需泛性质见证相等。 *)

Theorem context_universal_element_square {Γ E : C} (A : Ty T Γ)
    (u : ContextPairS T A E) (Hu : u ⦂ Univ(ContextPairF T A))
  : u[(context_iso_of_universal_element A u Hu).1]Pair[T, A]
      ≈S (context_proj T A; context_var T A).
Proof. exact (this (Hu (Γ ▹[T] A) (context_proj T A; context_var T A)).2). Qed.

End ContextUniversalPairs.

(** * Fixed Sums as Universal Pairs

    Fix types [A], [S] and [B] over the first extension. Universality on
    the double extension is supplemented by its specified base equation;
    neither the base arrow nor its equality witness is identified natively. *)

(** * 以泛配对刻画固定依赖和

    固定类型 [A]、[S] 及首扩张上的 [B]。双扩张上的泛性另带指定基底方程；
    不在原生意义下识别基底箭头或其相等见证。 *)

Section SigmaUniversalPairs.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T}.
Context {Γ : C} {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}.

(** Candidate-level data: one generic substitution-term pair, its universal
    property and equality of its base map with the composite display. *)

(** 候选层级数据：一个泛替换—项配对、其泛性质及其基底与复合展示的相等。 *)

Definition is_sigma_universal_pair
  := ∃ u : ContextPairS T S ((Γ ▹[T] A) ▹[T] B),
      (u ⦂ Univ(ContextPairF T S)) ∧
      u.1 ≈ context_proj T A ∘ context_proj T B.

(** A fixed sum supplies its generic pair by unpairing its stored inverse.
    The base witness is exactly the existing inverse-base equation. *)

(** 固定和通过拆解所存逆给出泛配对，基底见证恰为已有逆的基底方程。 *)

Definition sigma_universal_pair (HS : is_sigma_type T A S B)
  : is_sigma_universal_pair
  := (context_unpair_resp T S _ HS.1.2.1;
      (context_iso_universal_element T S (iso_symm HS.1), sigma_inverse_base T HS)).

(** Conversely, universal-element uniqueness gives the comparison while
    its generic-pair equation gives the required projection equation. *)

(** 反之，泛元素唯一性给出比较，其泛配对方程给出所需投影方程。 *)

Definition sigma_type_of_universal_pair (H : is_sigma_universal_pair)
  : is_sigma_type T A S B.
Proof.
  exists (context_iso_of_universal_element T S H.1 (fst H.2)).
  transitivity (H.1.1 ∘ (context_iso_of_universal_element T S H.1 (fst H.2)).1).
  - apply comp_r. symmetry. exact (snd H.2).
  - exact (context_universal_element_square T S H.1 (fst H.2)).1.
Defined.

(** These two presentations carry equivalent Type-valued existence data;
    no record equality, choice for other types or resizing is asserted. *)

(** 两种表述携带等价的 Type 值存在数据；不声称记录相等、其他类型的选择或大小重设。 *)

Definition sigma_iff_universal_pair
  : is_sigma_type T A S B ↔ is_sigma_universal_pair
  := (sigma_universal_pair, sigma_type_of_universal_pair).

(** Returning to a candidate recovers its original forward arrow in Hom
    equality, by the supplied generic element's uniqueness. *)

(** 返回候选后，由给定泛元素的唯一性，在 Hom 相等下恢复原正向箭头。 *)

Theorem sigma_universal_pair_forward (HS : is_sigma_type T A S B)
  : (sigma_type_of_universal_pair (sigma_universal_pair HS)).1.1 ≈ HS.1.1.
Proof.
  symmetry. apply (that ((fst (sigma_universal_pair HS).2)
    (Γ ▹[T] S) (context_proj T S; context_var T S)).2).
  transitivity (context_unpair_resp T S _ (HS.1.2.1 ∘ HS.1.1)).
  - symmetry. apply context_pair_sub_comp.
  - transitivity (context_unpair_resp T S _ id).
    + apply func_proper. exact (fst HS.1.2.2).
    + apply context_pair_sub_id.
Qed.

(** The inverse arrow is recovered too, without comparing inverse laws. *)

(** 逆箭头同样得到恢复，无需比较互逆定律。 *)

Theorem sigma_universal_pair_inverse (HS : is_sigma_type T A S B)
  : (sigma_type_of_universal_pair (sigma_universal_pair HS)).1.2.1 ≈ HS.1.2.1.
Proof.
  transitivity (HS.1.2.1 ∘ (HS.1.1 ∘
    (sigma_type_of_universal_pair (sigma_universal_pair HS)).1.2.1)).
  - rewrite <- comp_assoc, (fst HS.1.2.2), comp_id_l. reflexivity.
  - rewrite <- (sigma_universal_pair_forward HS),
      (snd (sigma_type_of_universal_pair (sigma_universal_pair HS)).1.2.2), comp_id_r.
    reflexivity.
Qed.

(** Returning to a universal pair recovers its specified pair equality,
    including the type boundary of its term, rather than equality of records. *)

(** 返回泛配对后恢复其指定配对相等，包括项的类型边界，而不是记录相等。 *)

Theorem sigma_universal_pair_roundtrip (H : is_sigma_universal_pair)
  : (sigma_universal_pair (sigma_type_of_universal_pair H)).1 ≈S H.1.
Proof.
  pose (i := context_iso_of_universal_element T S H.1 (fst H.2)).
  change (context_unpair_resp T S _ i.2.1 ≈S H.1).
  transitivity H.1[i.1]Pair[T, S][i.2.1]Pair[T, S].
  - apply (func_proper (context_pair_sub_resp T S i.2.1)).
    symmetry. apply context_universal_element_square.
  - transitivity H.1[i.1 ∘ i.2.1]Pair[T, S].
    + symmetry. apply context_pair_sub_comp.
    + transitivity H.1[id]Pair[T, S].
      * apply context_pair_sub_proper. exact (snd i.2.2).
      * apply context_pair_sub_id.
Qed.

End SigmaUniversalPairs.
