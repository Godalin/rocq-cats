From Cats Require Export
  Cat.Coproduct.Pointwise
  Cat.Coend.Core.

(** * Coends Preserve Pointwise Coproducts

    Start with chosen coends and a sum of kernels at each pair of
    objects. The diagonal sums supply the legs of a cowedge. The
    off-diagonal injections are jointly epic and give dinaturality. *)

(** * 余端保持逐点余积

    给定选定余端以及每对对象处的核的余积。对角处的余积给出余楔的腿；
    非对角处的注入联合为满态射，从而得到双自然性。 *)

Section Distribution.
Context {C D : Cat} {I : Type}
  (P : I → Fct ((C^op) ×C C) D) (W : Fct ((C^op) ×C C) D)
  (i : ∀ n, P n ⇒ W)
  (S : ∀ q, is_sum (P := λ n, P n q) (λ n, i n q))
  (HC : ∀ n, HasCoend D (P n)) `{HW : !HasCoend D W}.
Local Existing Instance HC.

Definition coend_sum
  : is_sum (P := λ n, coend[P n]) (W := coend[W]) (λ n, coend_map (i n)).
Proof.
  intros B f.
  pose (k := λ X : C, S (X,X) B (λ n, f n ∘ ιcoend[P n] X)).
  assert (E : ∀ (X : C) n, (k X).1 ∘ i n (X,X) ≈ f n ∘ ιcoend[P n] X).
  { intros X n. exact (this (k X).2 n). }
  assert (H : ∀ (X Y : C) (g : Hom X Y),
    (k X).1 ∘ fmap W (X := (Y,X)) (Y := (X,X)) (g,id)
      ≈ (k Y).1 ∘ fmap W (X := (Y,X)) (Y := (Y,Y)) (id,g)).
  { intros X Y g. apply (sum_ext (S (Y,X))). intro n.
    rewrite !comp_assoc, <- !(nat_naturality (i n)), <- !comp_assoc, !E,
      !comp_assoc. apply comp_proper; [reflexivity |].
    exact (cowedge_comm ιcoend[P n] g). }
  pose (K := CowedgeOf (F := W) (λ X, (k X).1) H).
  exists coend⟨K⟩. refine {|this := _; that := _|}.
  - intro n. apply coend_hom_ext. intro X.
    rewrite comp_assoc, coend_map_β, <- comp_assoc.
    etransitivity; [| exact (E X n)].
    apply comp_proper; [exact (coend_β K X) | reflexivity].
  - intros g G. apply coend_hom_ext. intro X.
    etransitivity; [| symmetry; exact (coend_β K X)].
    apply (that (k X).2). intro n.
    rewrite comp_assoc, <- coend_map_β, <- comp_assoc, G.
    reflexivity.
Defined.

End Distribution.
