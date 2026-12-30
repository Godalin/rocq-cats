From Cats Require Export
  CHL.Simple.Fragment.
From Cats.Set Require Import
  Subset
  Category.Core.
From Cats Require Import
  Cat.Isomorphism.

(** * Raw Syntax Isomorphism

    Fix a sequent. Compare terms and trees before imposing
    βη equations. The subset keeps each certificate available
    for computation while comparing only the IPC trees. *)

(** * 原始语法的同构

    固定相继式，在引入 βη 等式之前比较项与推导树。
    子集保留每份见证供计算使用，相等只比较 IPC 推导树。 *)

Section Raw.
Universes b e.
Context {V : Type@{b}} (Γ : Ctx V) (A : Ty V).

Local Definition syntax_set (X : Type@{b})
  : SetC@{b e}
  := MakeSetC X
    {|set_equiv := @eq X
    ; set_equivalence := ltac:(split; red; intros; congruence)
    |}.

(** Terms retain their syntax, including redexes. *)

(** 项保留原始语法，包括所有可约式。 *)

Definition RawTmS
  : SetC@{b e}
  := syntax_set (Tm Γ A).

(** Only derivations that stay in the fragment are admitted. *)

(** 只取始终位于片段内的推导。 *)

Definition RawProofS
  : SetC@{b e}
  := SubsetS (syntax_set (Tree Γ A)) InFragment.

(** Translation and decoding respect the specified equalities. *)

(** 翻译和解码保持各自的指定相等。 *)

#[program]
Definition deriv_of_tm_resp
  : RawTmS →r RawProofS
  := MakeFunS_resp
    {|resp_func t := (deriv_of_tm t; deriv_of_tm_fragment t)|}.
Next Obligation.
  intros t u h. exact (f_equal deriv_of_tm h).
Qed.

#[program]
Definition tm_of_deriv_resp
  : RawProofS →r RawTmS
  := MakeFunS_resp {|resp_func p := tm_of_deriv p.2|}.
Next Obligation.
  intros [p h] [q k] e. change (p = q) in e.
  destruct e. exact (tm_of_deriv_unique h k).
Qed.

(** Inverse laws hold before imposing the proof equations. *)

(** 施加证明等式之前就已满足互逆律。 *)

Definition raw_curry_howard_iso
  : RawProofS ≅[SetCat] RawTmS.
Proof.
  exists tm_of_deriv_resp, deriv_of_tm_resp. split.
  - intros [p h]. exact (deriv_of_tm_of_deriv h).
  - intro t. exact (tm_of_deriv_of_tm t).
Defined.

End Raw.
