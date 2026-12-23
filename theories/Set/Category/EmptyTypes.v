From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Terminal.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import Core.
From Cats.Set.Category Require Import CwF.
From Cats Require Import
  DTT.CwF
  DTT.Empty.

(** * Empty Codes Give Initial Extension Contexts

    A supplied map from the decoded code to the empty type suffices. No
    global empty code or new initial-object selection is installed. *)

(** * 空代码给出始扩张上下文

    只需给定从解码代码到空类型的映射，不安装全局空代码或新的始对象选择。 *)

Section CodeEmptyTypes.
Context {Code : SetC} (El : FamS Code) (u : Code)
  (Hu : El u → Empty_set).
Let HC := CodeExtensions El.
Local Existing Instance HC.

(** The context of the constant empty code is initial by empty elimination.
    Its universal maps retain the supplied decoded emptiness operation. *)

(** 常值空代码的上下文由空消去而为始对象；其泛映射保留给定的解码空性运算。 *)

Definition code_empty_type (Γ : SetC)
  : is_empty_type (CodeTyTmF El) (HC := CodeExtensions El)
      (@const_resp Γ Code u).
Proof.
  intros X.
  assert (h : (Γ ▹[CodeTyTmF El] (@const_resp Γ Code u)) →r X).
  { unshelve refine (MakeFunS_resp
    {|resp_func (x : Γ ▹[CodeTyTmF El] (@const_resp Γ Code u)) :=
        match Hu x.2 with end|}).
    intros x y p. destruct (Hu x.2). }
  exists h. split; [exact I |].
  intros f _ x. destruct (Hu x.2).
Defined.

(** Select the supplied empty code at every context. Stability uses
    primitive reflexivity; initiality is the preceding candidate construction.
    This model is explicit and never registered as a default. *)

(** 在每个上下文选择给定空代码。稳定性使用原始自反见证，始性复用前述候选构造；
    此模型显式启用，不注册为默认实例。 *)

Program Definition CodeEmptyTypes
  : HasEmptyType (CodeTyTmF El) (HC := CodeExtensions El)
  :=
  {|EmptyTy Γ := const[Γ] u
  ; empty_ty_sub Γ Δ σ := λ δ, reflexivity u
  ; empty_context_initial Γ := code_empty_type Γ
  |}.

End CodeEmptyTypes.
