From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal
  DTT.CwF
  DTT.Context.Initial
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat.

(** * Empty-Type Candidates from Initial Extension Contexts

    An initial extension context supplies dependent elimination and uniqueness.
    This is a sufficient candidate property, without a global choice of empty
    codes or an assertion that arbitrary reindexing preserves initiality. *)

(** * 由始扩张上下文给出的空类型候选

    始扩张上下文给出依赖消去及唯一性。这是充分的候选性质，不全局选择空代码，
    也不声称任意重索引都保持始性。 *)

Section EmptyTypes.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T}.

(** The chosen extension of the supplied type is an initial context. *)

(** 给定类型的选定扩张是始上下文。 *)

Definition is_empty_type {Γ : C} (A : Ty T Γ)
  := is_initial (Γ ▹[T] A).

(** Eliminate into an arbitrary motive over the empty extension context. *)

(** 消去到空扩张上下文上的任意动机中。 *)

Definition empty_elim {Γ : C} {A : Ty T Γ} (HA : is_empty_type A)
    (B : Ty T (Γ ▹[T] A))
  : Tm T (Γ ▹[T] A) B
  := initial_context_term T HA B.

(** Every dependent term is the eliminated term in specified equality. *)

(** 每个依赖项在指定相等下等于消去所得的项。 *)

Theorem empty_elim_unique {Γ : C} {A : Ty T Γ} (HA : is_empty_type A)
    (B : Ty T (Γ ▹[T] A)) (t : Tm T (Γ ▹[T] A) B)
  : t ≈S empty_elim HA B.
Proof. apply initial_context_term_unique. Qed.

(** Arbitrary designated motive conversion preserves elimination. *)

(** 任意指定动机转换都保持消去。 *)

Theorem empty_elim_conv {Γ : C} {A : Ty T Γ} (HA : is_empty_type A)
    {B D : Ty T (Γ ▹[T] A)} (e : B ≈S D)
  : e ▸[T] empty_elim HA B ≈S empty_elim HA D.
Proof. apply empty_elim_unique. Qed.

(** Elimination commutes with any map between supplied empty extension
    contexts. Initiality of both contexts is explicit. *)

(** 消去与给定空扩张上下文之间的任意映射交换，两边的始性都显式给定。 *)

Theorem empty_elim_sub {Γ Δ : C} {A : Ty T Γ} {D : Ty T Δ}
    (HA : is_empty_type A) (HD : is_empty_type D)
    (k : Hom (Δ ▹[T] D) (Γ ▹[T] A)) (B : Ty T (Γ ▹[T] A))
  : (empty_elim HA B)[k]Tm[T] ≈S empty_elim HD B[k]Ty[T].
Proof. apply empty_elim_unique. Qed.

End EmptyTypes.
