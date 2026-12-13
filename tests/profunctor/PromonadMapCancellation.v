From Cats Require Import Cat.Core Cat.Profunctor.Promonad.MapCancellation.
From CatsTests.profunctor Require Import PromonadFullInverse PromonadMap PromonadStrengthDescent.
Module Model.
Module M := PromonadFullInverse.Model.
Module A := M.A.
Module E := PromonadMap.Model.
Module T := PromonadStrengthDescent.Model.
Definition cu := promonad_map_comp_pure A.B.Q A.B.Q A.B.Q A.B.M.H A.B.M.H A.B.M.H
  E.M.a.1 A.I.1 (fst E.preservation) A.pure.
Definition cm := promonad_map_comp_seq A.B.Q A.B.Q A.B.Q A.B.M.H A.B.M.H A.B.M.H
  E.M.a.1 A.I.1 (snd E.preservation) A.sequencing.
Definition inner := PromonadCancelledInnerF A.B.Q A.B.Q A.B.Q A.B.M.H A.B.M.H A.B.M.H
  E.M.a.1 A.I.1 cu cm A.pure A.sequencing M.faithful.
Definition outer seed := PromonadCancelledOuterF T.B.Q T.Q T.Q T.B.M.H T.HQ T.HQ
  T.a IdN T.pure T.sequencing T.pure T.sequencing (T.full seed).
Example retained_inner (f : A.B.Q (tt,tt)) : @fmap E.K E.K inner tt tt f = E.M.a.1 (tt,tt) f := eq_refl.
Example erasure_computes : (@fmap E.K E.K inner tt tt A.B.M.E.reset) true = true := eq_refl.
Example retained_outer seed (f : T.Q (tt,tt)) : @fmap T.K T.K (outer seed) tt tt f = f := eq_refl.
Example different_preimages (f : T.Q (tt,tt))
  : (T.full T.B.M.E.flip tt tt f).1 false <> (T.full T.B.M.E.reset tt tt f).1 false.
Proof. discriminate. Qed.

(** Erasure can hide failure of pure preservation: faithfulness is essential. *)
Program Definition bad : A.B.Q ⇒ A.B.Q := MakeNat
  {|nt XY := MakeFunS_resp {|resp_func _ := A.B.M.E.reset|}|}
  {|nat_naturality := _|}.
Next Obligation. intros f g Eq z. reflexivity. Qed.
Next Obligation. intros x z. reflexivity. Qed.
Lemma hidden_pure (X Y : A.B.S.C) (f : Hom X Y)
  : E.M.a.1 (X,Y) (bad (X,Y) (promonad_pure A.B.M.H f)) ≈S promonad_pure A.B.M.H f.
Proof. intro z. reflexivity. Qed.
Lemma hidden_seq (X Y Z : A.B.S.C) (x : A.B.Q (X,Y)) (y : A.B.Q (Y,Z))
  : E.M.a.1 (X,Z) (bad (X,Z) (promonad_seq A.B.M.H x y)) ≈S
    promonad_seq A.B.M.H (E.M.a.1 (X,Y) (bad (X,Y) x)) (E.M.a.1 (Y,Z) (bad (Y,Z) y)).
Proof. intro z. reflexivity. Qed.
Lemma bad_not_pure : (bad (tt,tt) (promonad_pure A.B.M.H (@id A.B.S.C tt)) ≈S
  promonad_pure A.B.M.H (@id A.B.S.C tt)) → False.
Proof. intro H. specialize (H true). discriminate H. Qed.
End Model.
