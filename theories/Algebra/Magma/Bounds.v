From Cats Require Export
  Algebra.Magma.Category
  Cat.Terminal.
From Cats.Set.Category Require Import Core Initial Terminal.

(** * Empty and Singleton Magmas

    The empty domain forces the initial map. The singleton
    codomain makes every map into it multiplicative. *)

(** * 空原群与单点原群

    空定义域唯一确定始箭头。以单点原群为陪域的映射自动保持运算。 *)

Definition EmptyMagma@{u p l}
  : Magma@{u p l}
  := MakeMagma EmptyS
    {|bop x _ := x
    ; bop_proper _ _ e _ _ _ := e
    |}.

Definition TrivialMagma@{u p l}
  : Magma@{u p l}
  := MakeMagma UnitS
    {|bop (_ _ : UnitS) := tt
    ; bop_proper _ _ _ _ _ _ := tt
    |}.

Definition EmptyMagma_initial
  : @is_initial MagmaCat EmptyMagma.
Proof.
  intro M.
  unshelve eexists (@MakeMagmaMap EmptyMagma M
    (@init SetCat SetCat_HasInitial M) _).
  { constructor. intros x. destruct x. }
  split; [exact I |]. intros f _ x. destruct x.
Defined.

Definition TrivialMagma_terminal
  : @is_terminal MagmaCat TrivialMagma.
Proof.
  intro M.
  unshelve eexists (@MakeMagmaMap M TrivialMagma
    (@term SetCat SetCat_HasTerminal M) _).
  { constructor. intros. exact tt. }
  split; [exact I |]. intros f _ x. exact tt.
Defined.

#[global]
Instance MagmaCat_HasInitial
  : HasInitial MagmaCat
  :=
  {|hasOpTerminal :=
    Build_HasTerminal (MagmaCat^op) EmptyMagma
      EmptyMagma_initial
  |}.

#[global]
Instance MagmaCat_HasTerminal
  : HasTerminal MagmaCat
  := Build_HasTerminal MagmaCat TrivialMagma
    TrivialMagma_terminal.

(** Commutativity holds on both carriers. The induced category
    keeps the same homomorphisms and their equality. *)

(** 两个运算都满足交换律。诱导范畴沿用原有的同态及其相等关系。 *)

#[program]
Definition EmptyCommMagma
  : CommMagma
  := CommMagmaOfMagma EmptyMagma _.
Next Obligation. constructor. intros. exact tt. Qed.

#[program]
Definition TrivialCommMagma
  : CommMagma
  := CommMagmaOfMagma TrivialMagma _.
Next Obligation. constructor. intros. exact tt. Qed.

#[global]
Instance CommMagmaCat_HasInitial
  : HasInitial CommMagmaCat
  :=
  {|hasOpTerminal :=
    Build_HasTerminal (CommMagmaCat^op) EmptyCommMagma
      (λ X, EmptyMagma_initial X)
  |}.

#[global]
Instance CommMagmaCat_HasTerminal
  : HasTerminal CommMagmaCat
  := Build_HasTerminal CommMagmaCat TrivialCommMagma
    (λ X, TrivialMagma_terminal X).
