From Cats Require Export
  Cat.CCC.Presentation.Recursion.
From Cats Require Import
  DomainTheory.DCPO.CCC
  DomainTheory.DCPO.FixedPoint
  STLC.Types.Semantics
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope hom_scope.
#[local]
Open Scope order_scope.

(** * A Scott Model

    Only the domains interpreting atoms require a chosen
    bottom. Products and function spaces inherit it. *)

(** * Scott 模型

    只需为原子类型的解释选定最小元，积与函数空间均可继承。 *)

Section Domains.
Universes u i.
Constraint i < u.
Context {B : Type} (v : B → DCPO@{u u u i})
    (base : ∀ b, HasBottom (v b)).
Let C := DCPOCCC@{_ u _ i}.
Let V := TyI (C := C) v.

Local Definition least (A : Ty B) (x : V A)
    (h : ∀ y : V A, x ≤ y)
  : HasBottom (V A)
  := {|dualTop := @Build_HasTop (V A) DualOrder x h|}.

Fixpoint type_bottom (A : Ty B)
  : HasBottom (V A).
Proof.
  destruct A as [b| |X Y|X Y].
  - exact (base b).
  - exact (least ty_unit tt (λ _, tt)).
  - pose (x := type_bottom X). pose (y := type_bottom Y).
    refine (least (ty_prod X Y) (⊥, ⊥) _).
    intros [a b]. exact (bottom_leq a, bottom_leq b).
  - pose (y := type_bottom Y).
    refine (least (ty_arr X Y) (ScottConst ⊥) _).
    intros f a. apply bottom_leq.
Defined.

Definition fix_interp (X Y : Ty B) (c : FixOp B X Y)
  : Hom[C] (V X) (V Y).
Proof.
  destruct c as [A]. exact (@ScottFix (V A) (type_bottom A)).
Defined.

Lemma fix_interp_sound
  : satisfies_equations (T := FixTheory B) (C := C) v fix_interp.
Proof.
  intros X Y f g h. destruct h as [A].
  intro a. symmetry. exact (@kleene_fixed (V A) (type_bottom A) a).
Qed.

Definition FixInterpretF
  := ExprInterpretCCCF (T := FixTheory B) (C := C) v fix_interp
       fix_interp_sound.

Lemma fix_omega_bottom (A : Ty B)
  : expr_interp (C := C) (S := FixSignature B)
      v fix_interp (fix_omega B A) tt
    ≈S @bottom (V A) _ (type_bottom A).
Proof.
  pose (h := type_bottom A).
  apply leq_antisym; [|apply bottom_leq].
  apply kleene_leq. apply bottom_leq.
Qed.

(** Parallel arrows can still be distinguished by their action
    on a pair of elements of an atomic domain. *)

(** 在原子域中取一对元素，仍可用它们的像区分平行态射。 *)

Lemma fix_projections_distinct (b : B) (x y : v b)
    (h : ¬ (x ≈S y))
  : ¬ ExprEq (FixTheory B)
      (@e_fst (FixSignature B) (ty_base b) (ty_base b))
      (@e_snd (FixSignature B) (ty_base b) (ty_base b)).
Proof.
  intro p. apply h.
  exact (expr_interp_sound (T := FixTheory B) (C := C)
    v fix_interp fix_interp_sound p (x, y)).
Qed.

End Domains.
