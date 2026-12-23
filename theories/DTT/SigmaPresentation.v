From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Conversion
  DTT.Sigma.

(** * Transport between Double Presentations

    Fix chosen context extensions and one base. A specified equality between
    the result types transports their supplied sum presentations, even when
    the first and second types differ. All comparisons use Hom equality. *)

(** * 双重呈现之间的运输

    固定选定上下文扩张及同一基底。结果类型的指定相等运输给定和呈现，即使其
    第一和第二类型不同。全部比较使用 Hom 相等。 *)

Section SigmaPresentations.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T} {Γ : C}.

(** Read both presentations through their single extensions, retaining the
    supplied result-type conversion and both selected inverse maps. *)

(** 通过单次扩张读取两个呈现，保留给定结果类型转换及两个选定逆映射。 *)

Definition sigma_presentation_iso {A S A' R : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} {D : Ty T (Γ ▹[T] A')}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A' R D) (e : S ≈S R)
  : (Γ ▹[T] A ▹[T] B) ≅ (Γ ▹[T] A' ▹[T] D)
  := iso_trans (iso_symm HS.1) (iso_trans (context_conv_iso T e) HR.1).

(** The transport lies over the original base, without native code equality. *)

(** 运输位于原基底之上，无需原生代码相等。 *)

Theorem sigma_presentation_base {A S A' R : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} {D : Ty T (Γ ▹[T] A')}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A' R D) (e : S ≈S R)
  : (context_proj T A' ∘ context_proj T D) ∘ (sigma_presentation_iso HS HR e).1
      ≈ context_proj T A ∘ context_proj T B.
Proof.
  change ((context_proj T A' ∘ context_proj T D) ∘ ((HR.1.1 ∘ e^Ext[T]) ∘ HS.1.2.1)
    ≈ context_proj T A ∘ context_proj T B).
  rewrite <- !comp_assoc, HR.2, context_conv_proj. apply sigma_inverse_base.
Qed.

(** The inverse-presentation square exposes the exact supplied conversion. *)

(** 逆呈现方形显式保留确切的给定转换。 *)

Theorem sigma_presentation_inverse_square {A S A' R : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} {D : Ty T (Γ ▹[T] A')}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A' R D) (e : S ≈S R)
  : HR.1.2.1 ∘ (sigma_presentation_iso HS HR e).1 ≈ e^Ext[T] ∘ HS.1.2.1.
Proof.
  change (HR.1.2.1 ∘ ((HR.1.1 ∘ e^Ext[T]) ∘ HS.1.2.1) ≈ e^Ext[T] ∘ HS.1.2.1).
  rewrite <- !comp_assoc, (fst HR.1.2.2), comp_id_l. reflexivity.
Qed.

(** Changing the type-equality witness does not change the specified map. *)

(** 改变类型相等见证不改变指定映射。 *)

Theorem sigma_presentation_witness_independent {A S A' R : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} {D : Ty T (Γ ▹[T] A')}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A' R D) (e e' : S ≈S R)
  : (sigma_presentation_iso HS HR e).1 ≈ (sigma_presentation_iso HS HR e').1.
Proof.
  apply comp_r. apply comp_l. apply context_conv_witness_independent.
Qed.

(** Composing transports cancels the intermediate chosen presentation.
    Any witness with the composite endpoints is admissible. *)

(** 运输复合消去中间选定呈现；任意具有复合端点的见证均适用。 *)

Theorem sigma_presentation_comp {A S A' R A'' Q : Ty T Γ}
    {B : Ty T (Γ ▹[T] A)} {D : Ty T (Γ ▹[T] A')} {E : Ty T (Γ ▹[T] A'')}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A' R D)
    (HQ : is_sigma_type T A'' Q E) (e : S ≈S R) (d : R ≈S Q) (r : S ≈S Q)
  : (sigma_presentation_iso HR HQ d).1 ∘ (sigma_presentation_iso HS HR e).1
      ≈ (sigma_presentation_iso HS HQ r).1.
Proof.
  change (((HQ.1.1 ∘ d^Ext[T]) ∘ HR.1.2.1) ∘ ((HR.1.1 ∘ e^Ext[T]) ∘ HS.1.2.1)
    ≈ (HQ.1.1 ∘ r^Ext[T]) ∘ HS.1.2.1).
  rewrite !comp_assoc, <- (comp_assoc HR.1.2.1 HR.1.1), (fst HR.1.2.2), comp_id_l.
  rewrite <- !comp_assoc. apply comp_r. rewrite !comp_assoc. apply comp_l.
  symmetry. apply context_conv_comp.
Qed.

(** A self-transport is the identity for any supplied self-equality witness. *)

(** 任意给定自身相等见证所诱导的自身运输均为恒等。 *)

Theorem sigma_presentation_id {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
    (HS : is_sigma_type T A S B) (e : S ≈S S)
  : (sigma_presentation_iso HS HS e).1 ≈ id.
Proof.
  change ((HS.1.1 ∘ e^Ext[T]) ∘ HS.1.2.1 ≈ id).
  rewrite context_conv_id, comp_id_r. exact (snd HS.1.2.2).
Qed.

End SigmaPresentations.
