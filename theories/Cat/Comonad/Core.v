From Cats Require Export Cat.Monad.Core.

Local Open Scope monad_scope.

(** * Comonads

    A comonad on [C] is a monad on the opposite category. Read its
    endofunctor and natural transformations in [C], keeping the chosen
    maps and the original hom-set equalities. *)

(** * 余 Monad

    范畴 [C] 上的余 Monad 就是反范畴上的 Monad。在 [C] 中读取其自函子和
    自然变换，保留选定的映射及原来的 Hom 广集相等。 *)

Definition Comonad (C : Cat) := Monad (C^op).

(** The underlying endofunctor in the original direction. *)

(** 原方向上的底层自函子。 *)

Definition ComonadF {C : Cat} (Q : Comonad C)
  : Fct C C
  := T[Q]^unopF.

Declare Scope comonad_scope.
Delimit Scope comonad_scope with comonad.
Local Open Scope comonad_scope.

Notation "'W[' Q ']'" := (ComonadF Q)
  (at level 0, format "W[ Q ]")
  : comonad_scope.

(** ** Operations on a Fixed Comonad

    Reversing the unit and multiplication gives extraction and duplication.
    Both naturality squares come from the corresponding monad squares. *)

(** ** 固定余 Monad 上的运算

    反转单位和乘法，得到提取和复制。两条自然性方块均来自对应的 Monad 方块。 *)

Section Operations.
Context {C : Cat} (Q : Comonad C).

(** The counit extracts the current value. *)

(** 余单位提取当前值。 *)

Program Definition comonad_counit
  : W[Q] ⇒ IdF
  := MakeNat {|nt X := η[Q] X|} {|nat_naturality := _|}.
Next Obligation. symmetry. exact (nat_naturality (η[Q]) f). Qed.

(** Comultiplication duplicates the context. *)

(** 余乘法复制上下文。 *)

Program Definition comonad_comul
  : W[Q] ⇒ W[Q] ∘F W[Q]
  := MakeNat {|nt X := μ[Q] X|} {|nat_naturality := _|}.
Next Obligation. symmetry. exact (nat_naturality (μ[Q]) f). Qed.

End Operations.

Notation "'ε[' Q ']'" := (comonad_counit Q)
  (at level 0, format "ε[ Q ]")
  : comonad_scope.
Notation "'δ[' Q ']'" := (comonad_comul Q)
  (at level 0, format "δ[ Q ]")
  : comonad_scope.

(** ** Counit and Coassociativity Laws

    Read the three monad laws at each object of [C]. *)

(** ** 余单位律与余结合律

    在 [C] 的每个对象处读取三条 Monad 定律。 *)

Section ComonadLaws.
Context {C : Cat} (Q : Comonad C).

Lemma comonad_counit_l_component (X : C)
  : ε[Q] (W[Q] X) ∘ δ[Q] X ≈ id.
Proof. exact (monad_unit_l_component Q X). Qed.

Lemma comonad_counit_r_component (X : C)
  : fmap W[Q] (ε[Q] X) ∘ δ[Q] X ≈ id.
Proof. exact (monad_unit_r_component Q X). Qed.

Lemma comonad_coassoc_component (X : C)
  : δ[Q] (W[Q] X) ∘ δ[Q] X ≈ fmap W[Q] (δ[Q] X) ∘ δ[Q] X.
Proof. exact (monad_assoc_component Q X). Qed.

End ComonadLaws.
