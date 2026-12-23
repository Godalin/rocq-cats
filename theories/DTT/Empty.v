From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal
  Cat.Isomorphism
  DTT.CwF
  DTT.Context.Initial
  DTT.Context.Conversion
  DTT.Context.Pullback.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.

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

(** Specified type conversion preserves the candidate via the existing
    extension isomorphism and terminal transport in the opposite category. *)

(** 指定类型转换通过既有扩张同构及反范畴中的终性运输保持候选性质。 *)

Definition empty_type_conv {Γ : C} {A B : Ty T Γ}
    (e : A ≈S B) (HA : is_empty_type A)
  : is_empty_type B
  := @terminal_iso (C^op) (Γ ▹[T] A) (Γ ▹[T] B) HA
      ((context_conv_iso T (symmetry e))^opI).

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

(** ** Selected Stable Empty Types

    Select codes, their designated substitution equalities and initiality of
    their extension contexts. Elimination and coherence follow, rather than
    forming additional fields. No arbitrary pullback stability is assumed. *)

(** ** 选定稳定空类型

    选取代码、指定替换相等及其扩张上下文的始性。消去及相干性由此导出，不另设字段；
    不假设任意拉回都保持始性。 *)

Section ChosenEmptyTypes.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T}.

(** Fixed-presheaf selection tied to these same context extensions. *)

(** 固定预层上的选择，绑定于同一上下文扩张。 *)

Minks.Mixin HasEmptyType
  :=
  (** The chosen code at a context. *)

  (** 上下文中的选定代码。 *)

  { EmptyTy (Γ : C) : Ty T Γ

  (** A designated comparison after substitution, retained as a witness. *)

  (** 替换后的指定比较，作为见证保留。 *)

  ; empty_ty_sub {Γ Δ : C} (σ : Hom Δ Γ)
    : (EmptyTy Γ)[σ]Ty[T] ≈S EmptyTy Δ

  (** Each selected extension is initial. *)

  (** 每个选定扩张都是始上下文。 *)

  ; empty_context_initial (Γ : C) : is_empty_type T (EmptyTy Γ)
  }.

Context `{HE : !HasEmptyType}.

(** Reindexed selected codes are candidates by type conversion from the
    selected source code. No preservation of initiality by pullbacks is used. *)

(** 重索引后的选定代码通过来源选定代码的类型转换而成为候选；不使用拉回保持始性。 *)

Definition chosen_empty_type_sub {Γ Δ : C} (σ : Hom Δ Γ)
  : is_empty_type T (EmptyTy Γ)[σ]Ty[T]
  := empty_type_conv T (symmetry (empty_ty_sub σ)) (empty_context_initial Δ).

(** Elimination uses the stored initiality witness directly. *)

(** 消去直接使用所存始性见证。 *)

Definition chosen_empty_elim (Γ : C) (B : Ty T (Γ ▹[T] EmptyTy Γ))
  : Tm T (Γ ▹[T] EmptyTy Γ) B
  := empty_elim T (empty_context_initial Γ) B.

(** Convert the selected source code, then use the original substitution lift. *)

(** 转换来源处的选定代码，再使用原替换提升。 *)

Definition empty_context_map {Γ Δ : C} (σ : Hom Δ Γ)
  : Hom (Δ ▹[T] EmptyTy Δ) (Γ ▹[T] EmptyTy Γ)
  := σ^+[T, EmptyTy Γ] ∘ (symmetry (empty_ty_sub σ))^Ext[T].

(** The selected map lies over the supplied base substitution. *)

(** 选定映射位于给定基底替换之上。 *)

Theorem empty_context_map_proj {Γ Δ : C} (σ : Hom Δ Γ)
  : context_proj T (EmptyTy Γ) ∘ empty_context_map σ
      ≈ σ ∘ context_proj T (EmptyTy Δ).
Proof.
  unfold empty_context_map.
  rewrite <- comp_assoc, context_lift_proj, comp_assoc, context_conv_proj.
  reflexivity.
Qed.

(** All parallel maps from the selected empty context agree by initiality. *)

(** 选定空上下文出发的所有平行映射由始性而相等。 *)

Theorem empty_context_map_unique {Γ : C} {X : C}
    (f g : Hom (Γ ▹[T] EmptyTy Γ) X)
  : f ≈ g.
Proof.
  transitivity (empty_context_initial Γ X).1.
  - exact (that (empty_context_initial Γ X).2 f I).
  - symmetry. exact (that (empty_context_initial Γ X).2 g I).
Qed.

(** Respectfulness of the selected operation is derived from initiality. *)

(** 选定运算的保相等性由始性导出。 *)

Global Instance empty_context_map_proper {Γ Δ : C}
  : Proper (HomEq ==> HomEq) (@empty_context_map Γ Δ).
Proof. intros f g H. apply empty_context_map_unique. Qed.

(** Identity coherence compares arrows, not stability-law witnesses. *)

(** 恒等相干比较箭头，而不比较稳定性定律见证。 *)

Theorem empty_context_map_id (Γ : C)
  : empty_context_map (id[Γ]) ≈ id.
Proof. apply empty_context_map_unique. Qed.

(** Composition coherence retains the original lifted maps. *)

(** 复合相干保留原提升映射。 *)

Theorem empty_context_map_comp {Γ Δ Θ : C} (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  : empty_context_map (σ ∘ τ) ≈ empty_context_map σ ∘ empty_context_map τ.
Proof. apply empty_context_map_unique. Qed.

(** Chosen elimination commutes with these selected context maps. *)

(** 选定消去与这些选定上下文映射交换。 *)

Theorem chosen_empty_elim_sub {Γ Δ : C} (σ : Hom Δ Γ)
    (B : Ty T (Γ ▹[T] EmptyTy Γ))
  : (chosen_empty_elim Γ B)[empty_context_map σ]Tm[T]
      ≈S chosen_empty_elim Δ B[empty_context_map σ]Ty[T].
Proof. apply empty_elim_sub. Qed.

(** The same maps form an explicit context endofunctor. *)

(** 同一组映射组成显式上下文自函子。 *)

Program Definition EmptyContextF : Fct C C
  := MakeFct
    {|fobj Γ := Γ ▹[T] EmptyTy Γ
    ; fmap Γ Δ σ := empty_context_map σ
    ; isFct :=
        {|fmap_proper Γ Δ := empty_context_map_proper
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. apply empty_context_map_id. Qed.
Next Obligation. apply empty_context_map_comp. Qed.

(** The original projections form a natural transformation to identity;
    they are not asserted invertible. *)

(** 原投影组成指向恒等函子的自然变换；不声称它们可逆。 *)

Program Definition EmptyProjectionN : EmptyContextF ⇒ IdF
  := MakeNat {|nt Γ := context_proj T (EmptyTy Γ)|} {|nat_naturality := _|}.
Next Obligation. apply empty_context_map_proj. Qed.

End ChosenEmptyTypes.

Arguments EmptyTy {_} _ {_ _} _.
Arguments empty_ty_sub {_} _ {_ _ _ _} _.
Arguments empty_context_initial {_} _ {_ _} _.
