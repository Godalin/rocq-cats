From Cats Require Import
  STLC.TermDimapEmbedding
  STLC.TermFunctionSyntax
  STLC.TermFunctionMap
  STLC.TermFunctionIso
  STLC.TermIsoReflection
  STLC.TermEmbedding
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Product.Core
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Exponential.Core
  Cat.Exponential.Functor.
From Cats.Set.Category Require Import Core.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_sub_scope.

(** Original source actions and actual inverse data at the below bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A D U V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Local Instance below_products : HasProduct T := TyCat_HasProduct B.
Local Instance below_exponentials : HasExponential below_products := TyCat_HasExponential B.
Context (d : @Hom T D A) (g : @Hom T U V) (di : D ≅[T] A) (gi : U ≅[T] V).
Definition below_image := term_dimap_image A D U V d g.
Definition below_recovered := term_dimap_recovered A D U V d g.
Definition below_iso_forward := term_dimap_iso_forward A D U V di gi.
Definition below_iso_inverse := term_dimap_iso_inverse A D U V di gi.
Let original : @Hom T (ty_arr A U) (ty_arr D V) :=
 @exp_dimap T below_products below_exponentials A D U V d g.
Example below_rewrite
 : (fmap F original ∘Nv IdN) ≈N
   (TermFunctionMapN A D U V (fmap F d) (fmap F g) ∘Nv IdN).
Proof.
 assert (K : fmap F original ≈N TermFunctionMapN A D U V (fmap F d) (fmap F g))
   by exact (term_dimap_image A D U V d g).
 rewrite K. reflexivity.
Qed.
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)) (ρ : Ren Δ Γ).
Example below_rename
 : TmEq@{b e _} ((fmap F original Γ f)⟨ρ⟩) (fmap F original Δ (f⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (fmap F original)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) f) as H.
 change (TmEq@{b e _} (fmap F original Δ (f[RenSub ρ]))
   ((fmap F original Γ f)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
Example below_recovered_native
 : TermFunctionSub A D U V (fmap F d) (fmap F g) (ty_arr D V) 𝟘 =
   TermFunctionMapN A D U V (fmap F d) (fmap F g) (∅ ▻ ty_arr A U) (# 𝟘) := eq_refl.
Let imd : P D ≅N P A := TermSyntaxIsoImage D A di.
Let img : P U ≅N P V := TermSyntaxIsoImage U V gi.
Example below_inverse_native
 : (TermFunctionSyntaxIso A D U V imd img).2.1 (ty_arr A U) 𝟘 =
   TermFunctionInverseN A D U V imd img (∅ ▻ ty_arr D V) (# 𝟘) := eq_refl.
Let project : @Hom T (ty_prod A D) A := sub_empty ▻Sub tm_fst (# 𝟘).
Let duplicate : @Hom T U (ty_prod U U) := sub_empty ▻Sub tm_pair (# 𝟘) (# 𝟘).
Definition below_projection_duplication :=
 term_dimap_recovered A (ty_prod A D) U (ty_prod U U) project duplicate.
Fail Definition below_no_native_projection_duplication
 : TermFunctionSub A (ty_prod A D) U (ty_prod U U) (fmap F project) (fmap F duplicate)
    (ty_arr (ty_prod A D) (ty_prod U U)) 𝟘 =
   (@exp_dimap T below_products below_exponentials
     A (ty_prod A D) U (ty_prod U U) project duplicate)
     (ty_arr (ty_prod A D) (ty_prod U U)) 𝟘 := eq_refl.
End below.

(** Original source actions and actual inverse data at the above bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A D U V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Local Instance above_products : HasProduct T := TyCat_HasProduct B.
Local Instance above_exponentials : HasExponential above_products := TyCat_HasExponential B.
Context (d : @Hom T D A) (g : @Hom T U V) (di : D ≅[T] A) (gi : U ≅[T] V).
Definition above_image := term_dimap_image A D U V d g.
Definition above_recovered := term_dimap_recovered A D U V d g.
Definition above_iso_forward := term_dimap_iso_forward A D U V di gi.
Definition above_iso_inverse := term_dimap_iso_inverse A D U V di gi.
Let original : @Hom T (ty_arr A U) (ty_arr D V) :=
 @exp_dimap T above_products above_exponentials A D U V d g.
Example above_rewrite
 : (fmap F original ∘Nv IdN) ≈N
   (TermFunctionMapN A D U V (fmap F d) (fmap F g) ∘Nv IdN).
Proof.
 assert (K : fmap F original ≈N TermFunctionMapN A D U V (fmap F d) (fmap F g))
   by exact (term_dimap_image A D U V d g).
 rewrite K. reflexivity.
Qed.
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)) (ρ : Ren Δ Γ).
Example above_rename
 : TmEq@{b e _} ((fmap F original Γ f)⟨ρ⟩) (fmap F original Δ (f⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (fmap F original)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) f) as H.
 change (TmEq@{b e _} (fmap F original Δ (f[RenSub ρ]))
   ((fmap F original Γ f)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
Example above_recovered_native
 : TermFunctionSub A D U V (fmap F d) (fmap F g) (ty_arr D V) 𝟘 =
   TermFunctionMapN A D U V (fmap F d) (fmap F g) (∅ ▻ ty_arr A U) (# 𝟘) := eq_refl.
Let imd : P D ≅N P A := TermSyntaxIsoImage D A di.
Let img : P U ≅N P V := TermSyntaxIsoImage U V gi.
Example above_inverse_native
 : (TermFunctionSyntaxIso A D U V imd img).2.1 (ty_arr A U) 𝟘 =
   TermFunctionInverseN A D U V imd img (∅ ▻ ty_arr D V) (# 𝟘) := eq_refl.
Let project : @Hom T (ty_prod A D) A := sub_empty ▻Sub tm_fst (# 𝟘).
Let duplicate : @Hom T U (ty_prod U U) := sub_empty ▻Sub tm_pair (# 𝟘) (# 𝟘).
Definition above_projection_duplication :=
 term_dimap_recovered A (ty_prod A D) U (ty_prod U U) project duplicate.
Fail Definition above_no_native_projection_duplication
 : TermFunctionSub A (ty_prod A D) U (ty_prod U U) (fmap F project) (fmap F duplicate)
    (ty_arr (ty_prod A D) (ty_prod U U)) 𝟘 =
   (@exp_dimap T above_products above_exponentials
     A (ty_prod A D) U (ty_prod U U) project duplicate)
     (ty_arr (ty_prod A D) (ty_prod U U)) 𝟘 := eq_refl.
End above.
