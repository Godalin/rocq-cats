From Cats Require Export Cat.Profunctor.Promonad.Map.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Recovering Operational Maps from Computational Functor Laws

    Fix respectful maps on the original computation hom-setoids. Given
    functor laws on the identity object map and preservation of the selected
    pure lifting, naturality is derived, not supplied as another condition. *)

(** * 从计算函子律恢复运算映射

    固定原计算 Hom 广集上的保相等映射。给定恒等对象映射上的函子律及选定纯提升
    保持性，自然性由此导出，而非另作条件。 *)

Section Recovery.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q).
Context (m : ∀ (X Y : C), P (X,Y) →r Q (X,Y)).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Context (HF : @IsFct CP CQ (λ X, X) (λ X Y, m X Y)).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), m X Y pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).

(** Sequencing preservation is exactly the given composition law. *)

(** 顺序保持性恰为给定复合律。 *)

Lemma promonad_recovery_seq (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z))
  : m X Z (x ⋙ᵖ[HP] y) ≈S m X Y x ⋙ᵖ[HQ] m Y Z y.
Proof. exact (@fmap_comp CP CQ _ _ HF X Y Z y x). Qed.

(** Input action preservation follows from pure-first sequencing. *)

(** 输入作用保持性由纯第一步的顺序律导出。 *)

Lemma promonad_recovery_lmap (X X' Y : C) (f : Hom X' X) (x : P (X,Y))
  : m X' Y (lmap[P; f] x) ≈S lmap[Q; f] (m X Y x).
Proof.
  transitivity (m X' Y (pureᵖ[HP; f] ⋙ᵖ[HP] x)).
  - apply func_proper. symmetry. apply (promonad_unit_l (isPromonadOps HP)).
  - transitivity (pureᵖ[HQ; f] ⋙ᵖ[HQ] m X Y x).
    + transitivity (m X' X pureᵖ[HP; f] ⋙ᵖ[HQ] m X Y x).
      * apply promonad_recovery_seq.
      * apply promonad_seq_proper; [apply Hu|reflexivity].
    + apply (promonad_unit_l (isPromonadOps HQ)).
Qed.

(** Output action preservation follows from pure-last sequencing. *)

(** 输出作用保持性由纯最后一步的顺序律导出。 *)

Lemma promonad_recovery_rmap (X Y Y' : C) (g : Hom Y Y') (x : P (X,Y))
  : m X Y' (rmap[P; g] x) ≈S rmap[Q; g] (m X Y x).
Proof.
  transitivity (m X Y' (x ⋙ᵖ[HP] pureᵖ[HP; g])).
  - apply func_proper. symmetry. apply (promonad_unit_r (isPromonadOps HP)).
  - transitivity (m X Y x ⋙ᵖ[HQ] pureᵖ[HQ; g]).
    + transitivity (m X Y x ⋙ᵖ[HQ] m Y Y' pureᵖ[HP; g]).
      * apply promonad_recovery_seq.
      * apply promonad_seq_proper; [reflexivity|apply Hu].
    + apply (promonad_unit_r (isPromonadOps HQ)).
Qed.

(** Recover the natural map with the exact supplied respectful components. *)

(** 用完全相同的给定保相等分量恢复自然映射。 *)

Program Definition PromonadRecoveredN : P ⇒ Q := MakeNat
  {|nt XY := match XY as xy return (P xy →r Q xy) with (X,Y) => m X Y end|}
  {|nat_naturality := _|}.
Next Obligation.
  destruct X as [A B], Y as [A' B'], f as [f g]. intro x.
  change (m A' B' (dimap[P; f; g] x) ≈S dimap[Q; f; g] (m A B x)).
  rewrite (prof_dimap_l_r P f g x), (prof_dimap_l_r Q f g (m A B x)).
  transitivity (lmap[Q; f] (m A B' (rmap[P; g] x))).
  - apply promonad_recovery_lmap.
  - change (lmap[Q; f] (m A B' (rmap[P; g] x)) ≈S
      lmap[Q; f] (rmap[Q; g] (m A B x))).
    apply func_proper. apply promonad_recovery_rmap.
Qed.

(** Retain the original fixed-data functor laws, including their Proper token. *)

(** 保留原固定数据函子律，包括其保相等见证。 *)

Definition PromonadGivenF : Fct CP CQ
  := MakeFct
    {|fobj (X : CP) := (X : CQ)
    ; fmap X Y f := m X Y f
    ; isFct := HF
    |}.

(** The recovered lifting compares with the original functor by identities. *)

(** 恢复后的提升通过恒等与原函子比较。 *)

Program Definition PromonadRecoveredCompareN
  : PromonadMapF P Q HP HQ PromonadRecoveredN Hu promonad_recovery_seq ⇒ PromonadGivenF
  := MakeNat {|nt X := @id CQ X|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq CQ X Y (@comp CQ X Y Y (@id CQ Y) (m X Y f))
    (@comp CQ X X Y (m X Y f) (@id CQ X))).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ). reflexivity.
Qed.

(** Keep the same identity arrows as selected inverse components. *)

(** 保留相同恒等箭头作为选定逆分量。 *)

Definition PromonadRecoveredCompareIso
  : PromonadMapF P Q HP HQ PromonadRecoveredN Hu promonad_recovery_seq ≅N PromonadGivenF.
Proof.
  exists PromonadRecoveredCompareN. intro X. exists (@id CQ X).
  split; apply (@comp_id_l CQ).
Defined.

End Recovery.

(** ** Return to a Given Operational Map

    Starting with an operational natural map, recovery retains every component
    after lifting. Only NatEq is claimed, not equality of naturality records. *)

(** ** 返回给定运算映射

    从运算自然映射开始，提升后恢复保留每个分量。只断言 NatEq，而非自然性记录相等。 *)

Section Return.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) SetCat).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).

(** Lifting and recovering preserves the given map in specified equality. *)

(** 提升再恢复在指定相等中保持给定映射。 *)

Lemma promonad_recovery_return
  : PromonadRecoveredN P Q HP HQ (λ X Y, a (X,Y))
      (@isFct (PromonadCompCat P HP) (PromonadCompCat Q HQ)
        (PromonadMapF P Q HP HQ a Hu Hm)) Hu ≈N a.
Proof. intros [X Y] x. reflexivity. Qed.

End Return.
