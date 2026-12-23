From Cats.Set.Simplicial Require Import
  Cocycle.AutomorphismTransport.
From Cats Require Import Cat.CatCat.
Local Open Scope algebra_scope.

Section LargeCells.
Universes e h l u p.
Constraint e < h, h < l, l < u, u < p.
Context {M N : Monoid@{h e l}}
  (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  (H K : is_cocycle_homotopy_equiv a).
Let G := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Let J := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} N.
Definition Transport : Fct B(G) B(J) := CocycleAutTransportF a H.
Definition Comparison : B(G) ≅[CatCat] B(J) := cocycle_aut_transport_equivalence a H.

Example native_forward : (CocycleTransportCoreIso a H).1.1 = a.
Proof. reflexivity. Qed.
Example native_reverse : (CocycleTransportCoreIso a H).2.1.1 = H.1.
Proof. unfold CocycleTransportCoreIso. destruct H as [b [L R]]. reflexivity. Qed.
Example independent_choices (f : G)
  : @fmap _ _ Transport tt tt f ≈S @fmap _ _ (CocycleAutTransportF a K) tt tt f.
Proof. apply cocycle_aut_transport_choice. Qed.
Example native_map (f : G)
  : (@fmap _ _ Transport tt tt f).1 = (a ∘Nv f.1) ∘Nv H.1.
Proof. apply cocycle_aut_transport_map. Qed.
Example native_action (f : G) (x : N)
  : @fmap _ _ (CocycleAutActionF N) tt tt (@fmap _ _ Transport tt tt f) x ≈S
      @fmap _ _ (CocycleRecoveredF a) tt tt
        (@fmap _ _ (CocycleAutActionF M) tt tt f
          (@fmap _ _ (CocycleRecoveredF H.1) tt tt x)).
Proof. apply cocycle_aut_transport_action. Qed.
End LargeCells.

Section LargeEqualities.
Universes h e l p u.
Constraint h < e, e < l, l < p, p < u.
Context {M N : Monoid@{h e l}}
  (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  (H : is_cocycle_homotopy_equiv a).
Let G := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Let J := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} N.
Definition ReverseSizes : Fct B(G) B(J) := CocycleAutTransportF a H.
Definition ReverseComparison : B(G) ≅[CatCat] B(J) := cocycle_aut_transport_equivalence a H.
Example preserves_selected_inverse (f : G)
  : @fmap _ _ ReverseSizes tt tt (@inv _ _ _ (Group_hasInv G) f)
    ≈S @inv _ _ _ (Group_hasInv J) (@fmap _ _ ReverseSizes tt tt f).
Proof. apply cocycle_aut_transport_inv. Qed.
End LargeEqualities.
