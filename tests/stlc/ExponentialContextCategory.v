From Cats Require Import Cat.Exponential.ContextCategory Cat.Exponential.InternalHom
 Cat.Exponential.Core Cat.Core Cat.Natural Cat.Functor.Core Cat.Functor.FullyFaithful
 Cat.Product.Core Cat.Product.Transport.

(** Independent generic hom/equality bounds: hom_below. *)
Section hom_below.
Universes o h p l.
Constraint o < l, h < p, p < l.
Context (C : Cat@{o h p l l}) (HP : HasProduct C) (HE : HasExponential HP).
Context (U V W X Y Z : @Ob C) (s : @Hom C V W) (t : @Hom C U V).
Let K : Cat@{o h p l l} := @ExpContextCat C HP HE W.
Context (f : @Hom K X Y) (g : @Hom K Y Z).
Example hom_below_identity_native : @Cats.Cat.Core.id K X = @exp_id C HP HE X W := eq_refl.
Example hom_below_composition_native : @Cats.Cat.Core.comp K X Y Z g f = @exp_comp C HP HE W X Y Z g f := eq_refl.
Example hom_below_reindex_native
 : fmap (@ExpContextF C HP HE V W s) f = @comp C V W (@exp C HP HE Y X) f s := eq_refl.
Let unit := @ExpContextIdIso C HP HE W.
Example hom_below_unit_forward_native : unit.1 X = @exp_id C HP HE X W := eq_refl.
Example hom_below_unit_inverse_native : InvN unit.1 unit.2 X = @exp_id C HP HE X W := eq_refl.
Let associator := @ExpContextCompIso C HP HE U V W s t.
Example hom_below_comp_forward_native : associator.1 X = @exp_id C HP HE X U := eq_refl.
Example hom_below_comp_inverse_native : InvN associator.1 associator.2 X = @exp_id C HP HE X U := eq_refl.
Context (s' : @Hom C V W) (E : s ≈ s').
Let comparison := @ExpContextEqIso C HP HE V W s s' E.
Example hom_below_eq_forward_native : comparison.1 X = @exp_id C HP HE X V := eq_refl.
Example hom_below_eq_inverse_native : InvN comparison.1 comparison.2 X = @exp_id C HP HE X V := eq_refl.
Example hom_below_eq_path : @HomEq C V (@exp C HP HE Y X)
 (fmap (@ExpContextF C HP HE V W s) f) (fmap (@ExpContextF C HP HE V W s') f).
Proof.
 pose proof (nat_naturality comparison.1 f) as H.
 change (@exp_comp C HP HE V X Y Y (@exp_id C HP HE Y V)
   (@comp C V W (@exp C HP HE Y X) f s) ≈
   @exp_comp C HP HE V X X Y (@comp C V W (@exp C HP HE Y X) f s')
     (@exp_id C HP HE X V)) in H.
 rewrite (@exp_comp_id_l C HP HE V _ _ _), (@exp_comp_id_r C HP HE V _ _ _) in H.
 exact H.
Qed.
Context (i : @iso C V W) (k : @Hom C V (@exp C HP HE Y X)).
Let R := @ExpContextF C HP HE V W i.1.
Let H := @exp_context_fully_faithful C HP HE V W i.
Example hom_below_full_native : fully_faithful_preimage R H k =
 @comp C W V (@exp C HP HE Y X) k i.2.1 := eq_refl.
Example hom_below_full_path : @HomEq C V (@exp C HP HE Y X) (fmap R (fully_faithful_preimage R H k)) k.
Proof. exact (fully_faithful_image_preimage R H k). Qed.
Example hom_below_faithful_path (a b : @Hom K X Y) (L : fmap R a ≈ fmap R b) : a ≈ b.
Proof. exact (@exp_context_faithful C HP HE V W i X Y a b L). Qed.
Fail Definition hom_below_no_native_full : fmap R (fully_faithful_preimage R H k) = k := eq_refl.
End hom_below.

(** Independent generic hom/equality bounds: eq_below. *)
Section eq_below.
Universes o h p l.
Constraint o < l, p < h, h < l.
Context (C : Cat@{o h p l l}) (HP : HasProduct C) (HE : HasExponential HP).
Context (U V W X Y Z : @Ob C) (s : @Hom C V W) (t : @Hom C U V).
Let K : Cat@{o h p l l} := @ExpContextCat C HP HE W.
Context (f : @Hom K X Y) (g : @Hom K Y Z).
Example eq_below_identity_native : @Cats.Cat.Core.id K X = @exp_id C HP HE X W := eq_refl.
Example eq_below_composition_native : @Cats.Cat.Core.comp K X Y Z g f = @exp_comp C HP HE W X Y Z g f := eq_refl.
Example eq_below_reindex_native
 : fmap (@ExpContextF C HP HE V W s) f = @comp C V W (@exp C HP HE Y X) f s := eq_refl.
Let unit := @ExpContextIdIso C HP HE W.
Example eq_below_unit_forward_native : unit.1 X = @exp_id C HP HE X W := eq_refl.
Example eq_below_unit_inverse_native : InvN unit.1 unit.2 X = @exp_id C HP HE X W := eq_refl.
Let associator := @ExpContextCompIso C HP HE U V W s t.
Example eq_below_comp_forward_native : associator.1 X = @exp_id C HP HE X U := eq_refl.
Example eq_below_comp_inverse_native : InvN associator.1 associator.2 X = @exp_id C HP HE X U := eq_refl.
Context (s' : @Hom C V W) (E : s ≈ s').
Let comparison := @ExpContextEqIso C HP HE V W s s' E.
Example eq_below_eq_forward_native : comparison.1 X = @exp_id C HP HE X V := eq_refl.
Example eq_below_eq_inverse_native : InvN comparison.1 comparison.2 X = @exp_id C HP HE X V := eq_refl.
Example eq_below_eq_path : @HomEq C V (@exp C HP HE Y X)
 (fmap (@ExpContextF C HP HE V W s) f) (fmap (@ExpContextF C HP HE V W s') f).
Proof.
 pose proof (nat_naturality comparison.1 f) as H.
 change (@exp_comp C HP HE V X Y Y (@exp_id C HP HE Y V)
   (@comp C V W (@exp C HP HE Y X) f s) ≈
   @exp_comp C HP HE V X X Y (@comp C V W (@exp C HP HE Y X) f s')
     (@exp_id C HP HE X V)) in H.
 rewrite (@exp_comp_id_l C HP HE V _ _ _), (@exp_comp_id_r C HP HE V _ _ _) in H.
 exact H.
Qed.
Context (i : @iso C V W) (k : @Hom C V (@exp C HP HE Y X)).
Let R := @ExpContextF C HP HE V W i.1.
Let H := @exp_context_fully_faithful C HP HE V W i.
Example eq_below_full_native : fully_faithful_preimage R H k =
 @comp C W V (@exp C HP HE Y X) k i.2.1 := eq_refl.
Example eq_below_full_path : @HomEq C V (@exp C HP HE Y X) (fmap R (fully_faithful_preimage R H k)) k.
Proof. exact (fully_faithful_image_preimage R H k). Qed.
Example eq_below_faithful_path (a b : @Hom K X Y) (L : fmap R a ≈ fmap R b) : a ≈ b.
Proof. exact (@exp_context_faithful C HP HE V W i X Y a b L). Qed.
Fail Definition eq_below_no_native_full : fmap R (fully_faithful_preimage R H k) = k := eq_refl.
End eq_below.

From Cats Require Import
  STLC.Types.Category
  STLC.Category
  STLC.Set
  STLC.TermPresheaf.Embedding
  STLC.TermPresheaf.Core
  STLC.TermPresheaf.Composition.
From Cats.Set.Category Require Import Core.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_sub_scope.

(** Actual selected syntax identities, reindexing and context associator inverse. *)
Section Syntax.
Universes b e l.
Constraint b < e, e < l.
Context {B : Type@{b}} (Z A U V X Y : Ty B).
Let T := TyCat@{b e l} B.
Let PC : HasProduct T := TyCat_HasProduct B.
Let EC : HasExponential PC := TyCat_HasExponential B.
Let K := @ExpContextCat T PC EC Z.
Let C := CtxCat@{b e l} B.
Let P (S : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh S.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Context (f : @Hom K A U) (g : @Hom K U V) (s : @Hom T Y Z).
Example syntax_identity_lambda
 : @Cats.Cat.Core.id K A (ty_arr A A) 𝟘 = tm_lam (tm_snd (tm_pair (# (↑v 𝟘)) (# 𝟘))) := eq_refl.
Example syntax_reindex_substitution
 : fmap (@ExpContextF T PC EC Y Z s) f (ty_arr A U) 𝟘 = (f (ty_arr A U) 𝟘)[s] := eq_refl.
Example syntax_identity_image : fmap F (@Cats.Cat.Core.id K A) ≈N TermIdentityN Z A.
Proof. intros Γ z. reflexivity. Qed.
Example syntax_composition_image
 : fmap F (@Cats.Cat.Core.comp K A U V g f) ≈N TermComposeN Z A U V (fmap F g) (fmap F f).
Proof. exact (term_compose_image Z A U V g f). Qed.
Let i := @product_assoc T PC Z A U.
Let Q := @ExpContextF T PC EC _ _ i.1.
Let HQ := @exp_context_fully_faithful T PC EC _ _ i.
Context (k : @Hom T (ty_prod (ty_prod Z A) U) (ty_arr X Y)).
Example syntax_given_inverse_native
 : fully_faithful_preimage Q HQ k (ty_arr X Y) 𝟘 = (k (ty_arr X Y) 𝟘)[i.2.1] := eq_refl.
Example syntax_given_inverse_path
 : fmap Q (fully_faithful_preimage Q HQ k) ≈ k.
Proof. exact (fully_faithful_image_preimage Q HQ k). Qed.
End Syntax.
