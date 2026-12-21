From Cats Require Import Cat.Core Cat.Profunctor.Promonad.StrongConjugationHandler.
From CatsTests.profunctor Require Import PromonadConjugationHandler.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.
Module Model.
Module X := PromonadConjugationHandler.Positive.
Module S := X.S.
Definition SR := StrongProf_hasProfStrength X.R.
Definition Ha := prof_strength_hom_id (SP := S.SP).
Lemma boundary (Z Y : S.B.S.C)
  : @HomEq S.K (Z ⊗ Y) (Z ⊗ Y) (X.X.E.1 (Z ⊗ Y)) ((prof_strength (S := S.SP) Z) (X.X.E.1 Y)).
Proof. reflexivity. Qed.
Definition post := StrongPromonadConjugatePostHom S.B.S.MC X.P X.P X.R X.H X.H X.HR IdN S.a
  X.X.pure X.X.sequencing S.pure S.sequencing S.SP S.SP SR Ha S.strength S.reflected S.B.M.HS
  X.X.E boundary S.B.S.HC S.reflected.
Definition image := StrongPromonadConjugateImageHom S.B.S.MC X.P X.P X.R X.H X.H X.HR IdN S.a
  X.X.pure X.X.sequencing S.pure S.sequencing S.SP S.SP SR Ha S.strength S.B.M.HS
  X.X.E boundary S.B.S.HC S.reflected.
Definition comparison := strong_promonad_conjugate_post_hom_eq S.B.S.MC X.P X.P X.R X.H X.H X.HR IdN S.a
  X.X.pure X.X.sequencing S.pure S.sequencing S.SP S.SP SR Ha S.strength S.reflected S.B.M.HS
  X.X.E boundary S.B.S.HC S.reflected.
Definition context := promonad_handler_boundary_context S.B.S.MC X.P X.R X.H X.HR S.a S.pure S.sequencing
  S.SP SR S.strength X.X.E boundary.
Definition PP := MakeStrongProf X.P S.SP.
Definition RR := MakeStrongProf X.R SR.
Definition OP := StrongPromonadMonoidObj S.B.S.MC S.B.S.HC PP X.H S.reflected.
Definition OR := StrongPromonadMonoidObj S.B.S.MC S.B.S.HC RR X.HR S.B.M.HS.
Definition pair := @prof_comp_inject S.B.S.C S.B.S.C S.B.S.C PP PP tt tt
  (@hasProfCompCoend S.B.S.C S.B.S.C S.B.S.C PP PP (S.B.S.HC PP PP) tt tt) tt (true,true).
Definition mapped := @ProfCompMapN S.B.S.C S.B.S.C S.B.S.C PP RR PP RR
  (S.B.S.HC PP PP) (S.B.S.HC RR RR) post.1.1 post.1.1.
Example full_left : post.1.1 (tt,tt) ((m[OP]).1 (tt,tt) pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[OR]).1 (tt,tt) (mapped (tt,tt) pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example post_retains_image (x b : bool) : post.1.1 (tt,tt) x b = S.a (tt,tt) x b.
Proof. destruct x,b; reflexivity. Qed.
Example direct_retains_image (x b : bool) : image.1.1 (tt,tt) x b = S.a (tt,tt) x b.
Proof. destruct x,b; reflexivity. Qed.
Definition not_full := S.not_full.
End Model.
