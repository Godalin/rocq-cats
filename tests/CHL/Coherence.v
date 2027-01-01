From Cats Require Import
  CHL.Simple.CurryHoward
  CHL.Simple.Presheaf
  Cat.Natural
  Cat.Core
  Cat.Functor.Core
  Cat.CatCat
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.CCC.Model
  STLC.CCC
  STLC.Types.Category
  STLC.TermPresheaf.Core.

#[local]
Open Scope stlc_ctx_scope.

(* Forgetting structure computes to the expected maps. *)

Section Forget.
Universes b e l.
Constraint b < e, e < l.
Context (B : Type@{b}).

Definition CHLCategoryIso
  : (ProofCat B : Cat@{b b e l l}) ≅[CatCat] (CtxCat@{b e l} B)
  := iso_trans (ProofCategoryEquivalence B)
    (ContextCategoryEquivalence B).

Let E : ProofCCC B ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := CurryHowardLambekIso B.

Example CHLCategoryIso_forward
  : fmap CCCForgetF E.1 ≈ CHLCategoryIso.1.
Proof. reflexivity. Qed.

Example CHLCategoryIso_inverse
  : fmap CCCForgetF E.2.1 ≈ CHLCategoryIso.2.1.
Proof. reflexivity. Qed.

End Forget.

Section Singleton.
Universes b e l.
Constraint b < e, e < l.
Context {B : Type@{b}} {A U : Ty B}.
Let E : ProofCCC B ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := CurryHowardLambekIso B.

Example singleton_coherence
    (p : ProofArrow (to_formula A) (to_formula U))
  : fmap E.1 (X := to_formula A) (Y := to_formula U) p
    ≈ sub_extend sub_empty (to_term p).
Proof. reflexivity. Qed.

End Singleton.

Section Models.
Universes b e l.
Constraint b < e, e < l.
Context (B : Type@{b}).
Let P := ProofCCC B : CCC@{b b e l l}.
Let T := TyCat_CCC B : CCC@{b b e l l}.
Let C := CtxCat_CCC B : CCC@{b b e l l}.

Let ch : P ≅[CCCCat] T := CurryHowardIso B.
Let hl : T ≅[CCCCat] C := HowardLambekIso B.

Example CHLModelIso_forward
  : fmap (CCCModelForgetF B) (CHLModelIso B).1
    ≈ (iso_trans ch hl).1.
Proof.
  exact (IdN; nat_id_iso (fmap (CCCModelForgetF B)
    (CHLModelIso B).1)).
Qed.

Example CHLModelIso_inverse
  : fmap (CCCModelForgetF B) (CHLModelIso B).2.1
    ≈ (iso_trans ch hl).2.1.
Proof.
  exact (IdN; nat_id_iso (fmap (CCCModelForgetF B)
    (CHLModelIso B).2.1)).
Qed.

End Models.
