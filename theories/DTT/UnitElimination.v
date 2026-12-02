From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat
  DTT.CwF
  DTT.Context.Isomorphism
  DTT.Unit.

(** * Dependent Elimination for Unit-Type Candidates

    Fix chosen context extensions and a unit-type candidate. Its projection
    is invertible, so a term of a motive restricted to the selected unit
    section extends uniquely to the entire unit context. Reuse general
    term recovery along context retractions; no terminal context or global
    unit-code choice is required. *)

(** * 单位类型候选的依赖消去

    固定选定上下文扩张及单位类型候选。其投影可逆，因此动机沿选定单位截面限制后的项
    唯一扩张为整个单位上下文中的项。复用沿上下文收缩的一般项恢复，无需终上下文或
    全局单位代码选择。 *)

Section UnitElimination.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T} {Γ : C} {A : Ty T Γ}
  (HU : is_unit_type T A).
Let i := unit_type_proj_iso T HU.

(** Recover a dependent term from its value along the supplied unit section.
    The operation is respectful by the general recovery construction. *)

(** 从沿给定单位截面的值恢复依赖项，保相等性由一般恢复构造给出。 *)

Definition unit_elim_resp (B : Ty T (Γ ▹[T] A))
  : Tm T Γ B[i.1]Ty[T] →r Tm T (Γ ▹[T] A) B
  := tm_sub_retract_resp T i.1 (context_proj T A) (fst i.2) B.

(** Restricting elimination to the selected section recovers the base case. *)

(** 将消去结果限制到选定截面，恢复基础情形。 *)

Theorem unit_elim_β (B : Ty T (Γ ▹[T] A)) (b : Tm T Γ B[i.1]Ty[T])
  : (unit_elim_resp B b)[i.1]Tm[T] ≈S b.
Proof.
  exact (tm_sub_retract_η T i.1 (context_proj T A) (fst i.2) (snd i.2) B b).
Qed.

(** Eliminating the restriction of a term recovers that term. *)

(** 对项的限制进行消去，恢复原项。 *)

Theorem unit_elim_η (B : Ty T (Γ ▹[T] A)) (t : Tm T (Γ ▹[T] A) B)
  : unit_elim_resp B t[i.1]Tm[T] ≈S t.
Proof. apply tm_sub_retract_β. Qed.

(** The computation equation uniquely determines the eliminated term in
    its specified equality, without comparing elimination-function records. *)

(** 计算方程在指定相等下唯一确定消去所得项，无需比较消去函数记录。 *)

Theorem unit_elim_unique (B : Ty T (Γ ▹[T] A)) (b : Tm T Γ B[i.1]Ty[T])
    (t : Tm T (Γ ▹[T] A) B) (H : t[i.1]Tm[T] ≈S b)
  : t ≈S unit_elim_resp B b.
Proof.
  apply (tm_sub_inj T i.1 (context_proj T A) (fst i.2) B).
  transitivity b; [exact H | symmetry; apply unit_elim_β].
Qed.

(** Elimination and restriction form a term-setoid isomorphism whose maps
    are the original transparent operations. *)

(** 消去与限制组成项广集同构，其映射就是原来的透明运算。 *)

Definition unit_elim_iso (B : Ty T (Γ ▹[T] A))
  : Tm T Γ B[i.1]Ty[T] ≅[SetCat] Tm T (Γ ▹[T] A) B.
Proof.
  exists (unit_elim_resp B), (tm_sub T i.1).
  split; intros t; [apply unit_elim_β | apply unit_elim_η].
Defined.

End UnitElimination.

(** ** Naturality across Unit-Projection Squares

    Fix two unit-type candidates and a commuting square of their
    projections. Invertibility forces its upper map to commute with the
    selected sections. Elimination then commutes with that square, retaining
    any supplied comparison of the base-case motive types. The square need
    not be supplied with a separate pullback property. *)

(** ** 单位投影方形上的自然性

    固定两个单位类型候选及其投影的交换方形。可逆性迫使上方映射与选定截面交换；
    消去因此与该方形交换，保留任意给定的基础情形动机类型比较。
    无需另行提供方形的拉回性质。 *)

Section UnitEliminationSquares.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T} {Γ Δ : C} {A : Ty T Γ} {D : Ty T Δ}
  (HU : is_unit_type T A) (HK : is_unit_type T D)
  (σ : Hom Δ Γ) (k : Hom (Δ ▹[T] D) (Γ ▹[T] A))
  (H : context_proj T A ∘ k ≈ σ ∘ context_proj T D).
Let i := unit_type_proj_iso T HU.
Let j := unit_type_proj_iso T HK.

(** A commuting projection square also commutes with the selected inverses. *)

(** 交换投影方形也与选定逆交换。 *)

Theorem unit_elim_section_square
  : k ∘ j.1 ≈ i.1 ∘ σ.
Proof.
  apply (iso_cancel_l (context_proj T A; i)).
  rewrite <- !comp_assoc, H, comp_assoc, (snd j.2), (snd i.2).
  rewrite comp_id_r, comp_id_l. reflexivity.
Qed.

(** The section square supplies the required motive comparison. Clients
    may instead supply another witness with these same endpoints. *)

(** 截面方形提供所需动机比较，使用者也可提供具有相同端点的其他见证。 *)

Definition unit_elim_motive_square (B : Ty T (Γ ▹[T] A))
  : B[k]Ty[T][j.1]Ty[T] ≈S B[i.1]Ty[T][σ]Ty[T]
  := transitivity (ty_sub_comp T k j.1 B)
      (transitivity (ty_sub_equiv T unit_elim_section_square B)
        (symmetry (ty_sub_comp T i.1 σ B))).

(** Elimination commutes with any commuting unit-projection square.
    The explicit motive boundary is always available from the preceding
    helper, and is not required to equal that helper's witness. *)

(** 消去与任意交换单位投影方形交换。显式动机边界总可由前一辅助构造获得，
    无需它与辅助构造的见证相等。 *)

Theorem unit_elim_square (B : Ty T (Γ ▹[T] A))
    (e : B[k]Ty[T][j.1]Ty[T] ≈S B[i.1]Ty[T][σ]Ty[T])
    (b : Tm T Γ B[i.1]Ty[T])
  : (unit_elim_resp T HU B b)[k]Tm[T] ≈S
      unit_elim_resp T HK B[k]Ty[T] (symmetry e ▸[T] b[σ]Tm[T]).
Proof.
  apply (tm_sub_inj T j.1 (context_proj T D) (fst j.2) B[k]Ty[T]).
  apply (tm_conv_inj T e).
  transitivity b[σ]Tm[T].
  - transitivity (unit_elim_resp T HU B b)[i.1]Tm[T][σ]Tm[T].
    + exact (tm_sub_square T k j.1 i.1 σ unit_elim_section_square B e
        (unit_elim_resp T HU B b)).
    + apply func_proper. apply unit_elim_β.
  - symmetry.
    transitivity (e ▸[T] (symmetry e ▸[T] b[σ]Tm[T])).
    + apply func_proper. apply unit_elim_β.
    + apply transpS_inv.
Qed.

End UnitEliminationSquares.
