From Cats Require Export
  Cat.Profunctor.StrongAssociator
  Cat.Profunctor.StrongUnit
  Cat.Profunctor.Coherence.
From Cats Require Import Cat.Monoidal.Bifct.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Coherent Strong Composition Comparisons

    The original naturality, triangle and pentagon equations lift to
    strength-preserving maps because their equality compares underlying
    transformations. Keep every supplied coend and stored strength; no
    equality of preservation witnesses or global coend model is required. *)

(** * 相干的强复合比较

    原自然性、三角形和五边形方程提升为保持强度的映射方程，因为其相等比较
    底层变换。保留每个给定 coend 及存储强度，不要求保持性见证相等或全局
    coend 模型。 *)

(** ** A Natural Associator Family

    Supply composition choices only for pairs of strong profunctors.
    The inverse ordered-value reassociation has the orientation of an
    ordinary tensor associator. Its naturality uses the existing inverse
    square for arbitrary strength-preserving input maps. *)

(** ** 自然结合子族

    只为强 profunctor 对给出复合选择。有序值重结合的逆具有通常张量结合子的
    方向，其自然性使用任意保持强度输入映射的已有逆方块。 *)

Section NaturalFamily.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf _ MC, HasProfComp C C C Q P).

Let T := StrongProfCompF MC HC.
Let t Q P := @StrongProfComp C MC Q P (HC Q P).
Let a R Q P := @StrongProfAssociator C MC R Q P
  (HC Q P) (HC R Q) (HC R (t Q P)) (HC (t R Q) P).

(** Components keep the original specified inverse reassociation maps. *)

(** 分量保留原指定逆重结合映射。 *)

Program Definition StrongProfAssociatorFctN
  : Tensor3LF T ⇒ Tensor3RF T
  := MakeNat {|nt '((R,Q),P) := (a R Q P).2.1|} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [[R Q] P], Y as [[R' Q'] P'], f as [[γ β] α].
  exact (@prof_associator_inv_natural C C C C R R' Q Q' P P'
    (HC Q P) (HC R Q) (HC R (t Q P)) (HC (t R Q) P)
    (HC Q' P') (HC R' Q') (HC R' (t Q' P')) (HC (t R' Q') P')
    α.1 β.1 γ.1).
Qed.

(** The original forward reassociation is the selected component inverse. *)

(** 原正向重结合为选定分量逆。 *)

Definition StrongProfAssociatorFct
  : Tensor3LF T ≅N Tensor3RF T.
Proof.
  exists StrongProfAssociatorFctN. intros [[R Q] P].
  exact (iso_symm (a R Q P)).2.
Defined.

End NaturalFamily.

(** ** The Strong Hom Triangle

    Fix two strong profunctors and exactly the five composition families
    occurring in the Hom triangle. Only the Hom carrier and equality need
    fit the value bounds. The underlying triangle already holds on the
    complete coends and ignores preservation records. *)

(** ** 强 Hom 三角形

    固定两个强 profunctor 及 Hom 三角形中恰好五个复合族。只需 Hom 载体与
    相等容纳于值界。底层三角形已在完整 coend 上成立，并忽略保持性记录。 *)

Section Triangle.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (Q P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC).
Let I : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC
  := StrongHomProf MC.
Context `{HP : !HasProfComp C C C I P}.
Context `{HQ : !HasProfComp C C C Q I}.
Let IP := @StrongProfComp C MC I P HP.
Let QI := @StrongProfComp C MC Q I HQ.
Context `{HL : !HasProfComp C C C Q IP}.
Context `{HR : !HasProfComp C C C QI P}.
Context `{HPQ : !HasProfComp C C C Q P}.

Let a := @StrongProfAssociator C MC Q I P HP HQ HL HR.
Let left_route := @StrongProfCompMap C MC QI Q P P HR HPQ
  (@StrongProfRightUnitor C MC Q HQ).1 (strong_prof_id P).
Let right_route := @StrongProfCompMap C MC Q Q IP P HL HPQ
  (strong_prof_id Q) (@StrongProfLeftUnitor C MC P HP).1.

(** Both routes remove the same middle Hom arrow in designated equality. *)

(** 两路在指定相等下消去同一个中间 Hom 箭头。 *)

Lemma strong_prof_triangle
  : @HomEq (@StrongProfCat _ MC) _ _
      (@comp (@StrongProfCat _ MC) _ _ _ left_route a.1) right_route.
Proof. exact (@prof_triangle C C C Q P HP HQ HL HR HPQ). Qed.

End Triangle.

(** ** The Strong Pentagon

    Fix four strong profunctors and the twelve composition families of
    the five parenthesizations. No Hom unit or bound on the base category
    is required. The already proved fourfold equation compares the same
    underlying arrows, retaining all Type-valued strength witnesses. *)

(** ** 强五边形

    固定四个强 profunctor 及五种括号方式中的十二个复合族。不需要 Hom 单位
    或基范畴大小界。已有四重方程比较同一底层箭头，保留全部 Type 值强度见证。 *)

Section Pentagon.
Context {C : Cat} (MC : HasMonoidal C) (S R Q P : @StrongProf _ MC).
Context `{HPQ : !HasProfComp C C C Q P}.
Context `{HQR : !HasProfComp C C C R Q}.
Context `{HRS : !HasProfComp C C C S R}.
Let QP := @StrongProfComp C MC Q P HPQ.
Let RQ := @StrongProfComp C MC R Q HQR.
Let SR := @StrongProfComp C MC S R HRS.
Context `{HPQR : !HasProfComp C C C R QP}.
Context `{HRQP : !HasProfComp C C C RQ P}.
Context `{HSRQ : !HasProfComp C C C S RQ}.
Context `{HRSQ : !HasProfComp C C C SR Q}.
Let RQP := @StrongProfComp C MC R QP HPQR.
Let RQP' := @StrongProfComp C MC RQ P HRQP.
Let SRQ := @StrongProfComp C MC S RQ HSRQ.
Let SRQ' := @StrongProfComp C MC SR Q HRSQ.
Context `{H0 : !HasProfComp C C C S RQP}.
Context `{H1 : !HasProfComp C C C SR QP}.
Context `{H2 : !HasProfComp C C C S RQP'}.
Context `{H3 : !HasProfComp C C C SRQ P}.
Context `{H4 : !HasProfComp C C C SRQ' P}.

Let short_first := @StrongProfAssociator C MC S R QP HPQR HRS H0 H1.
Let short_last := @StrongProfAssociator C MC SR Q P HPQ HRSQ H1 H4.
Let inner_first := @StrongProfAssociator C MC R Q P HPQ HQR HPQR HRQP.
Let inner_last := @StrongProfAssociator C MC S R Q HQR HRS HSRQ HRSQ.
Let long_first := @StrongProfCompMap C MC S S RQP RQP' H0 H2
  (strong_prof_id S) inner_first.1.
Let long_middle := @StrongProfAssociator C MC S RQ P HRQP HSRQ H2 H3.
Let long_last := @StrongProfCompMap C MC SRQ SRQ' P P H3 H4
  inner_last.1 (strong_prof_id P).

(** The short and long paths agree on the entire fourfold composite. *)

(** 短路与长路在整个四重复合上相同。 *)

Lemma strong_prof_pentagon
  : @HomEq (@StrongProfCat _ MC) _ _
      (short_last.1 ∘ short_first.1)
      (@comp (@StrongProfCat _ MC) _ _ _ long_last (long_middle.1 ∘ long_first)).
Proof.
  exact (@prof_pentagon C C C C C S R Q P HPQ HQR HRS
    HPQR HRQP HSRQ HRSQ H0 H1 H2 H3 H4).
Qed.

End Pentagon.
