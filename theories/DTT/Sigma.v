From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  Cat.Isomorphism
  Cat.Section
  DTT.CwF
  DTT.Context.Section
  DTT.Context.Extension
  DTT.Context.Representation.

(** * Dependent-Sum Candidates

    A candidate compares a supplied single extension with two successive
    extensions over the same base. It selects an isomorphism, not global
    sum codes or equality of context objects. Fix a type-and-term functor
    with chosen extensions; no terminal context is required. *)

(** * 依赖和候选

    候选在同一基底上比较给定的单次扩张与两次连续扩张。它指定一个同构，
    并不全局选择和代码，也不要求上下文对象相等。固定带选定扩张的类型—项函子，
    无需终上下文。 *)

Section SigmaCandidates.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T}.

(** A dependent-sum candidate retains the comparison and its base equation. *)

(** 依赖和候选保留比较同构及其基底方程。 *)

Definition is_sigma_type {Γ : C} (A S : Ty T Γ)
    (B : Ty T (Γ ▹[T] A))
  := ∃ i : (Γ ▹[T] S) ≅ ((Γ ▹[T] A) ▹[T] B),
      (context_proj T A ∘ context_proj T B) ∘ i.1 ≈ context_proj T S.

(** The inverse comparison also lies over the original base. *)

(** 逆比较同样位于原基底之上。 *)

Theorem sigma_inverse_base {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
  : context_proj T S ∘ HS.1.2.1 ≈ context_proj T A ∘ context_proj T B.
Proof.
  rewrite <- HS.2, comp_assoc, (snd HS.1.2.2), comp_id_r. reflexivity.
Qed.

(** The universal pairing at any source context uses the supplied inverse
    after the existing extension pairing. *)

(** 任意源上下文上的泛配对在已有扩张配对之后使用给定逆。 *)

Definition sigma_pair_arrow {Γ Δ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (h : Hom Δ (Γ ▹[T] A)) (b : Tm T Δ B[h]Ty[T])
  : Hom Δ (Γ ▹[T] S) := HS.1.2.1 ∘ ⟨h; b⟩[T, B].

(** The full universal property reuses isomorphism postcomposition and
    extension representation, without another universal-property proof. *)

(** 完整泛性质复用同构后合成及扩张表示，不另证一套泛性质。 *)

Definition sigma_pair_universal {Γ Δ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (h : Hom Δ (Γ ▹[T] A)) (b : Tm T Δ B[h]Ty[T])
  : is_unique (R := @HomEq C Δ (Γ ▹[T] S))
      (λ k, HS.1.1 ∘ k ≈ ⟨h; b⟩[T, B]) (sigma_pair_arrow HS h b)
  := iso_postcomp_universal HS.1 ⟨h; b⟩[T, B].

(** The universal arrow retains the first coordinate's original base map. *)

(** 泛箭头保留第一坐标的原基底映射。 *)

Theorem sigma_pair_arrow_base {Γ Δ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (h : Hom Δ (Γ ▹[T] A)) (b : Tm T Δ B[h]Ty[T])
  : context_proj T S ∘ sigma_pair_arrow HS h b ≈ context_proj T A ∘ h.
Proof.
  unfold sigma_pair_arrow. rewrite <- comp_assoc, sigma_inverse_base,
    comp_assoc, context_pair_β1. reflexivity.
Qed.

(** Precomposition agrees with dependent substitution, including its
    specified type-composition conversion. *)

(** 预合成与依赖替换相符，并保留指定的类型复合转换。 *)

Theorem sigma_pair_arrow_sub {Γ Δ Θ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (h : Hom Δ (Γ ▹[T] A)) (b : Tm T Δ B[h]Ty[T]) (τ : Hom Θ Δ)
  : sigma_pair_arrow HS h b ∘ τ ≈ sigma_pair_arrow HS (h ∘ τ)
      (ty_sub_comp T h τ B ▸[T] b[τ]Tm[T]).
Proof.
  unfold sigma_pair_arrow. rewrite comp_assoc. apply comp_l.
  apply context_pair_comp.
Qed.

(** A term splits into a section of the composite display map. *)

(** 项分解为复合展示映射的截面。 *)

Definition sigma_split_resp {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
  : Tm T Γ S →r Sec(context_proj T A ∘ context_proj T B)
  := section_of_map_resp HS.1.1 HS.2 ∘r term_to_section_resp T S.

(** A section of the double extension gives a term using the chosen inverse. *)

(** 双重扩张的截面通过选定逆给出一个项。 *)

Definition sigma_join_resp {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
  : Sec(context_proj T A ∘ context_proj T B) →r Tm T Γ S
  := section_to_term_resp T S ∘r
      section_of_map_resp HS.1.2.1 (sigma_inverse_base HS).

(** Joining after splitting recovers the original term. *)

(** 分解后再合并恢复原项。 *)

Theorem sigma_η {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (t : Tm T Γ S)
  : sigma_join_resp HS (sigma_split_resp HS t) ≈S t.
Proof.
  transitivity ((t^Sec[T, S])^Tm[T, S]); [|apply term_section_β].
  apply (func_proper (section_to_term_resp T S)). change (HS.1.2.1 ∘ (HS.1.1 ∘ (t^Sec[T, S]).1)
    ≈ (t^Sec[T, S]).1).
  rewrite <- comp_assoc, (fst HS.1.2.2), comp_id_l. reflexivity.
Qed.

(** Splitting after joining recovers both dependent coordinates together. *)

(** 合并后再分解同时恢复两个依赖坐标。 *)

Theorem sigma_β {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (s : Sec(context_proj T A ∘ context_proj T B))
  : sigma_split_resp HS (sigma_join_resp HS s) ≈S s.
Proof.
  change (HS.1.1 ∘ ((sigma_join_resp HS s)^Sec[T, S]).1 ≈ s.1).
  transitivity (HS.1.1 ∘ (HS.1.2.1 ∘ s.1)).
  - apply comp_l. exact (term_section_η T S
      (section_of_map_resp HS.1.2.1 (sigma_inverse_base HS) s)).
  - rewrite <- comp_assoc, (snd HS.1.2.2), comp_id_l. reflexivity.
Qed.

(** The term universal property raises the two setoids to explicit common
    carrier and equality bounds. The native term and Hom equality levels
    remain independent; this wrapper is not a resizing principle. *)

(** 项的泛性质将两个广集显式提升到共同的载体与相等上界；原项与 Hom 的相等
    层级保持独立，此包装并非大小重设原理。 *)

Definition sigma_term_iso@{v q +} {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
  : LiftS@{_ _ v q} (Tm T Γ S) ≅[SetCat]
      LiftS@{_ _ v q} Sec(context_proj T A ∘ context_proj T B).
Proof.
  exists ((sigma_split_resp HS)^↑S), ((sigma_join_resp HS)^↑S). split.
  - intros [t]. constructor. apply sigma_η.
  - intros [s]. constructor. apply sigma_β.
Defined.

(** Pair a section of the first display with a term over that very section.
    The second coordinate uses its supplied boundary, not native equality. *)

(** 将首个展示的截面与恰在该截面上的项配对；第二坐标使用给定边界而非原生相等。 *)

Program Definition sigma_pair_section {Γ : C} {A : Ty T Γ}
    (B : Ty T (Γ ▹[T] A)) (s : Sec(context_proj T A))
    (b : Tm T Γ B[s.1]Ty[T])
  : Sec(context_proj T A ∘ context_proj T B)
  := (⟨s.1; b⟩[T, B]; _).
Next Obligation. rewrite comp_assoc, context_pair_β1. exact s.2. Qed.

(** Transparent introduction from an ordinary first term and dependent second term. *)

(** 从普通首项及依赖第二项给出透明引入。 *)

Definition sigma_pair {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (a : Tm T Γ A) (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T])
  : Tm T Γ S
  := sigma_join_resp HS (sigma_pair_section B (a^Sec[T, A]) b).

(** Introduction preserves second-term equality, derived from the original
    pairing law and the respectful joining map. *)

(** 引入保持第二项相等，由原配对定律及保相等的合并映射导出。 *)

Global Instance sigma_pair_proper {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (a : Tm T Γ A)
  : Proper (carrier_equiv (Tm T Γ B[(a^Sec[T, A]).1]Ty[T]) ==>
      carrier_equiv (Tm T Γ S)) (sigma_pair HS a).
Proof.
  intros b c H. apply (func_proper (sigma_join_resp HS)).
  apply context_pair_proper. exact H.
Qed.

(** The first projection is a section with its original right-inverse witness. *)

(** 第一投影为截面，保留其原右逆见证。 *)

Program Definition sigma_first_section {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (t : Tm T Γ S)
  : Sec(context_proj T A)
  := (context_proj T B ∘ (sigma_split_resp HS t).1; _).
Next Obligation. rewrite <- comp_assoc. exact (sigma_split_resp HS t).2. Qed.

(** Respectfulness of the first section follows from composition and the
    already respectful splitting map. *)

(** 首截面的保相等性由复合及已有分解映射的保相等性导出。 *)

Global Instance sigma_first_section_proper {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
  : Proper (carrier_equiv (Tm T Γ S) ==>
      carrier_equiv Sec(context_proj T A)) (sigma_first_section HS).
Proof.
  intros t u H. apply comp_l.
  exact (func_proper (sigma_split_resp HS) t u H).
Qed.

(** First term projection uses the existing section-to-term map. *)

(** 首项投影复用现有截面到项的映射。 *)

Definition sigma_fst {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (t : Tm T Γ S)
  : Tm T Γ A := (sigma_first_section HS t)^Tm[T, A].

(** First projection respectfulness is derived, not an additional axiom. *)

(** 首投影的保相等性为导出定律，并非额外公理。 *)

Global Instance sigma_fst_proper {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
  : Proper (carrier_equiv (Tm T Γ S) ==> carrier_equiv (Tm T Γ A))
      (sigma_fst HS).
Proof.
  intros t u H. apply (func_proper (section_to_term_resp T A)).
  exact (sigma_first_section_proper HS t u H).
Qed.

(** The second projection lives over the native first section. *)

(** 第二投影位于原生首截面之上。 *)

Definition sigma_snd {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (t : Tm T Γ S)
  : Tm T Γ B[(sigma_first_section HS t).1]Ty[T]
  := ty_sub_comp T (context_proj T B) (sigma_split_resp HS t).1 B
      ▸[T] (context_var T B)[(sigma_split_resp HS t).1]Tm[T].

(** The first beta law is term equality, not equality of sections' proofs. *)

(** 第一条 beta 律是项相等，而非截面证明的相等。 *)

Theorem sigma_fst_β {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (a : Tm T Γ A) (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T])
  : sigma_fst HS (sigma_pair HS a b) ≈S a.
Proof.
  transitivity ((a^Sec[T, A])^Tm[T, A]); [|apply term_section_β].
  apply (func_proper (section_to_term_resp T A)). change (context_proj T B ∘
    (sigma_split_resp HS (sigma_pair HS a b)).1 ≈ (a^Sec[T, A]).1).
  transitivity (context_proj T B ∘ (sigma_pair_section B (a^Sec[T, A]) b).1).
  - apply comp_l. exact (sigma_β HS (sigma_pair_section B (a^Sec[T, A]) b)).
  - apply context_pair_β1.
Qed.

(** Both beta coordinates use the existing dependent-pair equality. Its first
    component is the exact boundary used to transport the second component. *)

(** 两个 beta 坐标使用已有依赖配对相等；第一分量恰为运输第二分量所用的边界。 *)

Theorem sigma_coordinates_β {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (a : Tm T Γ A) (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T])
  : context_unpair_resp T B Γ (sigma_split_resp HS (sigma_pair HS a b)).1
      ≈S ((a^Sec[T, A]).1; b).
Proof.
  transitivity (context_unpair_resp T B Γ
    (sigma_pair_section B (a^Sec[T, A]) b).1).
  - apply (func_proper (context_unpair_resp T B Γ)).
    exact (sigma_β HS (sigma_pair_section B (a^Sec[T, A]) b)).
  - exact (snd (context_pair_data_iff T B (context_proj T B)
      (context_var T B) (a^Sec[T, A]).1 b ⟨(a^Sec[T, A]).1; b⟩[T, B])
      (@this _ _ _ _ _ (context_pair_universal T B (a^Sec[T, A]).1 b))).
Qed.

(** The second beta law exposes its specified first-coordinate boundary.
    The witness is the one from the joint coordinate comparison. *)

(** 第二条 beta 律显式给出首坐标的指定边界，其见证来自联合坐标比较。 *)

Definition sigma_snd_β {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B)
    (a : Tm T Γ A) (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T])
  : ∃ e : (sigma_first_section HS (sigma_pair HS a b)).1 ≈ (a^Sec[T, A]).1,
      ty_sub_equiv T e B ▸[T] sigma_snd HS (sigma_pair HS a b) ≈S b
  := sigma_coordinates_β HS a b.

(** Reconstruct a term from its native first section and second projection.
    This eta law needs no equality of boundary or inverse witnesses. *)

(** 从原生首截面及第二投影重构项；此 eta 律无需边界或逆见证相等。 *)

Theorem sigma_reconstruct {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (t : Tm T Γ S)
  : sigma_join_resp HS (sigma_pair_section B (sigma_first_section HS t)
      (sigma_snd HS t)) ≈S t.
Proof.
  transitivity (sigma_join_resp HS (sigma_split_resp HS t)); [|apply sigma_η].
  apply (func_proper (sigma_join_resp HS)).
  symmetry. exact (context_pair_η T B (sigma_split_resp HS t).1).
Qed.

(** Ordinary term eta uses the section comparison to transport the second
    projection to the section induced by the recovered first term. *)

(** 普通项的 eta 律通过截面比较，将第二投影运输到恢复首项所诱导的截面。 *)

Theorem sigma_pair_η {Γ : C} {A S : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type A S B) (t : Tm T Γ S)
  : sigma_pair HS (sigma_fst HS t)
      (ty_sub_equiv T (symmetry (term_section_η T A (sigma_first_section HS t))) B
        ▸[T] sigma_snd HS t) ≈S t.
Proof.
  transitivity (sigma_join_resp HS (sigma_pair_section B
    (sigma_first_section HS t) (sigma_snd HS t))); [|apply sigma_reconstruct].
  apply (func_proper (sigma_join_resp HS)).
  apply (context_pair_equiv T B (term_section_η T A (sigma_first_section HS t))).
  apply transpS_inv.
Qed.

End SigmaCandidates.
