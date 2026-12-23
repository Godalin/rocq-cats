From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Section
  Cat.Functor.Core
  DTT.CwF
  DTT.Context.Section.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.

(** * Dependent Terms over an Initial Context

    Use a supplied initiality witness, not a globally selected initial object.
    The existing term/section correspondence turns its universal arrows into
    terms. Equality always compares terms or arrows, never law records. *)

(** * 始上下文上的依赖项

    使用给定的始性见证，而不全局选择始对象。既有项与截面的对应把泛箭头转为项；
    相等只比较项或箭头，不比较定律记录。 *)

Section InitialContext.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T} {Γ : C} (HΓ : is_initial Γ).

(** The supplied universal arrow to the extension is a section, since all
    endomorphisms of the initial context agree. Its arrow stays unchanged. *)

(** 给定的指向扩张的泛箭头是截面，因为始上下文的所有自同态相等；箭头保持原样。 *)

Definition initial_context_section (A : Ty T Γ)
  : Sec(context_proj T A).
Proof.
  exists (HΓ (Γ ▹[T] A)).1.
  transitivity (HΓ Γ).1.
  - exact (that (HΓ Γ).2 _ I).
  - symmetry. exact (that (HΓ Γ).2 _ I).
Defined.

(** Extract the dependent term using the existing transparent section map. *)

(** 用既有透明截面映射提取依赖项。 *)

Definition initial_context_term (A : Ty T Γ)
  : Tm T Γ A
  := (initial_context_section A)^Tm[T, A].

(** Every term is the extracted term in specified term equality. *)

(** 每个项都在指定项相等下等于提取所得的项。 *)

Theorem initial_context_term_unique (A : Ty T Γ) (t : Tm T Γ A)
  : t ≈S initial_context_term A.
Proof.
  transitivity (t^Sec[T, A])^Tm[T, A].
  - symmetry. apply term_section_β.
  - apply func_proper.
    exact (that (HΓ (Γ ▹[T] A)).2 _ I).
Qed.

(** Any designated comparison of motive types preserves the unique term. *)

(** 动机类型之间的任意指定比较都保持唯一项。 *)

Theorem initial_context_term_conv {A B : Ty T Γ} (e : A ≈S B)
  : e ▸[T] initial_context_term A ≈S initial_context_term B.
Proof. apply initial_context_term_unique. Qed.

End InitialContext.

(** ** Substitution between Initial Contexts

    Both initiality witnesses are supplied. Initiality of a context is not
    asserted to survive arbitrary pullback or substitution. *)

(** ** 始上下文之间的替换

    两个始性见证都显式给定；不声称上下文的始性在任意拉回或替换下保持。 *)

Section InitialContextSubstitution.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T} {Γ Δ : C}
  (HΓ : is_initial Γ) (HΔ : is_initial Δ).

(** Substitution preserves the selected terms up to specified equality. *)

(** 替换在指定相等下保持选定的项。 *)

Theorem initial_context_term_sub (σ : Hom Δ Γ) (A : Ty T Γ)
  : (initial_context_term T HΓ A)[σ]Tm[T]
      ≈S initial_context_term T HΔ A[σ]Ty[T].
Proof. apply initial_context_term_unique. Qed.

End InitialContextSubstitution.
