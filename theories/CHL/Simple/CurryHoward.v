From Cats Require Export
  CHL.Simple.Translation
  Logic.IPC.CCC.Universal
  STLC.Model.
From Cats Require Import
  STLC.TypeCategory
  Cat.CatCat
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Isomorphism
  Cat.Functor.Core
  Cat.Functor.Cartesian
  Cat.Natural
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.CCC.Model
  Cat.Equivalence.CCC.

#[local]
Open Scope list_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.

(** * Comparing Independently Generated Models

    The objects of the logic model are formulas. The type
    model uses types, and the context model uses finite
    contexts. The comparison fixes every atom up to the
    specified generator isomorphism. *)

(** * 比较独立生成的模型

    逻辑模型以公式为对象，类型模型以类型为对象，上下文模型
    以有限上下文为对象。比较在指定的生成元同构意义下保持
    每个原子。 *)

Section Comparison.
Universes b e l.
Context (B : Type@{b}).
Let P := ProofModel B : CCCModel@{b l b b e} B.
Let T := TyModel B : CCCModel@{b l b b e} B.
Let C := CtxModel B : CCCModel@{b l b b e} B.

Definition IPCTypeModelIso
  : P ≅[CCCModelCat B] T
  := initial_unique (ProofModel_initial B)
       (TyModel_initial B).

Definition IPCContextModelIso
  : P ≅[CCCModelCat B] C
  := iso_trans IPCTypeModelIso (HowardLambekModelIso B).

Definition IPCContextCCCIso
  : P ≅[CCCCat] C
  := (fmap (CCCModelForgetF B) IPCContextModelIso.1;
      fct_is_iso (CCCModelForgetF B)
        IPCContextModelIso.1 IPCContextModelIso.2).

Definition IPCContextCatIso
  : P ≅[CatCat] C
  := (fmap CCCForgetF IPCContextCCCIso.1;
      fct_is_iso CCCForgetF IPCContextCCCIso.1 IPCContextCCCIso.2).

(** ** Syntactic Maps between the Free Models

    Send a single-premise proof to the singleton substitution
    containing its translated term. In reverse, translate the sole
    component of the substitution. Both functors use the existing
    categories and their chosen products and exponentials.
    The functor and preservation signatures keep the equation
    level [e] distinct from the law bound [l] in [CCCModelCat]. *)

(** ** 自由模型之间的语法映射

    把单前提证明送到由翻译所得项组成的单变量代换。反向翻译代换的
    唯一分量。两个函子都沿用已有范畴及其选定的积与指数。
    函子及保持性声明分别指定 [CCCModelCat] 中的等式层级 [e]
    和定律的宇宙界 [l]。 *)

#[program]
Definition ProofToTypeF
  : Fct@{b b e l b l b b e l} P T
  := MakeFct
    {|fobj := to_type
    ; fmap _ _ p := sub_empty ▻Sub to_term p
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros p q h U [x|u]; [destruct x|destruct u].
  exact (to_term_eq h).
Qed.
Next Obligation.
  intros U [x|u]; [destruct x|destruct u]. reflexivity.
Qed.
Next Obligation.
  intros U [x|u]; [destruct x|destruct u].
  apply tm_eq_of_eq.
  refine (to_term_substitute f (X :: nil) (single_assignment g)
    (sub_empty ▻Sub to_term g) _).
  intros V [u|[]]. destruct u. reflexivity.
Qed.

#[program]
Definition TypeToProofF
  : Fct@{b b e l b l b b e l} T P
  := MakeFct
    {|fobj := to_formula
    ; fmap _ Y σ := to_proof (σ Y 𝟘)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros σ τ h. exact (to_proof_eq (h _ 𝟘)).
Qed.
Next Obligation. apply pe_refl. Qed.
Next Obligation.
  apply pe_tree.
  refine (to_proof_subst (f Z 𝟘) (∅ ▻ X) g
    (single_assignment (to_proof (g Y 𝟘))) _).
  intros U [x|u]; [destruct x|destruct u]. reflexivity.
Qed.

(** The raw round trips give chosen preimages of arrows.
    Essential surjectivity uses just the index equations. *)

(** 原始语法上的往返律给出态射的原像。本质满性仅用指标等式。 *)

Definition ProofToTypeF_fully_faithful
  : is_fully_faithful ProofToTypeF.
Proof.
  split.
  - intros X Y σ. exists (read_proof (X :: nil) Y (σ _ 𝟘)).
    intros U [x|u]; [destruct x|destruct u].
    exact (tm_eq_of_eq (to_term_read_proof (X :: nil) Y (σ _ 𝟘))).
  - intros X Y p q h.
    exact (to_term_reflect (p := p) (q := q) (h _ 𝟘)).
Defined.

Definition TypeToProofF_fully_faithful
  : is_fully_faithful TypeToProofF.
Proof.
  split.
  - intros X Y p.
    exists (sub_empty ▻Sub read_term (Γ := ∅ ▻ X) (A := Y) p).
    exact (pe_tree (to_proof_read_term (Γ := ∅ ▻ X) (A := Y) p)).
  - intros X Y σ τ h U [x|u]; [destruct x|destruct u].
    pose proof (read_term_eq (Γ := ∅ ▻ X) (A := Y)
      (p := to_proof (σ Y 𝟘)) (q := to_proof (τ Y 𝟘)) h) as k.
    rewrite !read_term_to_proof in k. exact k.
Defined.

Definition ProofToTypeF_IsCCCF
  : IsCCCF@{l l l l b b e b l b b e l} ProofToTypeF.
Proof.
  refine (@FullyFaithful_IsCCCF P T ProofToTypeF
    ProofToTypeF_fully_faithful _ _).
  - intro X. exists (to_formula X).
    exact (EqualityIso (C := T) (eq_sym (type_roundtrip X))).
  - split.
    + constructor. exact (@terminal_universal T _).
    + constructor. intros X Y.
      exact (@product_universal T _ (to_type X) (to_type Y)).
Defined.

Definition TypeToProofF_IsCCCF
  : IsCCCF@{l l l l b b e b l b b e l} TypeToProofF.
Proof.
  refine (@FullyFaithful_IsCCCF T P TypeToProofF
    TypeToProofF_fully_faithful _ _).
  - intro X. exists (to_type X).
    exact (EqualityIso (C := P) (eq_sym (formula_roundtrip X))).
  - split.
    + constructor. exact (@terminal_universal P _).
    + constructor. intros X Y.
      exact (@product_universal P _ (to_formula X) (to_formula Y)).
Defined.

(** The inverse laws and agreement with the universal maps
    follow from uniqueness out of the two initial objects. *)

(** 两个始对象给出的唯一性同时证明逆律以及与泛映射的相容性。 *)

Definition CurryHowardModelIso
  : P ≅[CCCModelCat B] T.
Proof.
  exists (CCCModelMapOfIso (X := P) (Y := T)
    (CCCFctOfIsCCCF ProofToTypeF ProofToTypeF_IsCCCF)
    (λ _, iso_refl)).
  exists (CCCModelMapOfIso (X := T) (Y := P)
    (CCCFctOfIsCCCF TypeToProofF TypeToProofF_IsCCCF)
    (λ _, iso_refl)).
  split; apply initial_arrow_eq.
  - exact (ProofModel_initial B).
  - exact (TyModel_initial B).
Defined.

Lemma IPCTypeModelIso_forward
  : IPCTypeModelIso.1 ≈ CurryHowardModelIso.1.
Proof. apply initial_arrow_eq. exact (ProofModel_initial B). Qed.

Lemma IPCTypeModelIso_inverse
  : IPCTypeModelIso.2.1 ≈ CurryHowardModelIso.2.1.
Proof. apply initial_arrow_eq. exact (TyModel_initial B). Qed.

Definition CHLModelIso
  : P ≅[CCCModelCat B] C
  := iso_trans CurryHowardModelIso (HowardLambekModelIso B).

Lemma IPCContextModelIso_forward
  : IPCContextModelIso.1 ≈ CHLModelIso.1.
Proof. apply initial_arrow_eq. exact (ProofModel_initial B). Qed.

Lemma IPCContextModelIso_inverse
  : IPCContextModelIso.2.1 ≈ CHLModelIso.2.1.
Proof. apply initial_arrow_eq. exact (CtxModel_initial B). Qed.

(** Forget the generator comparisons, then CCC preservation.
    Both steps keep the action on arrows. *)

(** 先遗忘生成元的比较，再遗忘笛卡尔闭结构的保持性。
    两步都保留函子在态射上的作用。 *)

Definition CurryHowardIso
  : P ≅[CCCCat] T
  := (fmap (CCCModelForgetF B) CurryHowardModelIso.1;
      fct_is_iso (CCCModelForgetF B) _ CurryHowardModelIso.2).

Definition ProofCategoryEquivalence
  : (P : Cat) ≅[CatCat] (T : Cat)
  := (fmap CCCForgetF CurryHowardIso.1;
      fct_is_iso CCCForgetF _ CurryHowardIso.2).

Definition CurryHowardLambekIso
  : P ≅[CCCCat] C
  := iso_trans CurryHowardIso (HowardLambekIso B).

End Comparison.
