From Cats Require Export
  Cat.Applicative.Lifting.
From Cats Require Import
  Cat.WellPointed.

Local Open Scope monoidal_scope.
Local Open Scope applicative_scope.

(** * Commutative Applicatives

    Exchanging the inputs before pairing has the same effect as exchanging
    the results afterwards. This square uses only the chosen products. *)

(** * 交换 Applicative

    配对前交换输入与配对后交换结果具有相同的效应。此方块只使用选定的积。 *)

Minks.Mixin IsCommApplicative {C : Cat}
    `{HT : !HasTerminal C} `{HP : !HasProduct C} (A : Applicative C)
  :=
  { applicative_pair_comm (X Y : C)
    : fmap A σₚ[X; Y] ∘ φ₂[A; X; Y]
      ≈ φ₂[A; Y; X] ∘ σₚ[A X; A Y]
  }.

Arguments applicative_pair_comm {_ _ _ _ _} _ _.

(** ** Exchange in a Shared Context

    For an Applicative on chosen finite products, compare binary liftings
    in either order. Global inputs suffice to test the law when points
    detect equality of arrows. *)

(** ** 共享上下文中的交换

    在选定有限积上的 Applicative 中比较两种次序的二元提升。若全局点能检测
    态射相等，只需在全局输入上检验此律。 *)

Section Exchange.
Context {C : Cat} `{HT : !HasTerminal C} `{HP : !HasProduct C}
  (A : Applicative C).

(** Transpose the ordinary operation when
    exchanging its two computations. *)

(** 交换两个计算时，将普通运算的输入次序也反转。 *)

Lemma applicative_combine_comm `{H : !IsCommApplicative A}
    {W X Y Z : C} (h : Hom (Y × X) Z)
    (u : Hom W (A X)) (v : Hom W (A Y))
  : lift₂[A; h ∘ σₚ[X; Y]; u; v] ≈ lift₂[A; h; v; u].
Proof.
  unfold applicative_combine, lax_lift2.
  rewrite fmap_comp, (comp_assoc (fmap A h)), applicative_pair_comm,
    !comp_assoc.
  apply comp_proper; [reflexivity |]. apply comp_proper; [reflexivity |].
  change (⟨π2, π1⟩ ∘ ⟨u, v⟩ ≈ ⟨v, u⟩).
  rewrite product_comp_r, product_β1, product_β2. reflexivity.
Qed.

(** Test the symmetry square on pairs of global points. *)

(** 在全局点对上检验对称方块。 *)

Program Definition GlobalPair_IsCommApplicative `{P : !IsWellPointed HT}
    (H : ∀ {X Y : C} (u : Hom 1 (A X)) (v : Hom 1 (A Y)),
      lift₂[A; σₚ[X; Y]; u; v] ≈ lift₂[A; id; v; u])
  : IsCommApplicative A
  := {|applicative_pair_comm := _|}.
Next Obligation.
  apply (well_pointed_ext (IsWellPointed := P)). intro x.
  pose proof (H X Y (π1 ∘ x) (π2 ∘ x)) as E.
  unfold applicative_combine, lax_lift2 in E.
  rewrite fmap_id, comp_id_l, <- product_η in E.
  rewrite (comp_assoc φ₂[A; Y; X]).
  etransitivity; [exact E |]. apply comp_proper; [reflexivity |].
  change (⟨π2 ∘ x, π1 ∘ x⟩ ≈ ⟨π2, π1⟩ ∘ x).
  symmetry. apply product_comp_r.
Qed.

End Exchange.
