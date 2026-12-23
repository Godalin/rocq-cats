From Cats Require Import
  Cat.Computational.Arrow.Commutative
  Cat.Computational.Freyd.
From Cats.Set.Computational Require Import KleisliApply.
From Cats.Set.Category Require Import
  Core
  Terminal
  Product
  Monoid.
From Cats.Set Require Import
  Constant.

Local Open Scope monoidal_scope.
Local Open Scope monad_scope.

(** * Stateful Computation on Setoids

    A computation returns a value and a new state. All maps respect the
    specified equalities. The chosen strength and derived Applicative are
    explicit values; importing this module selects no model instance. *)

(** * 广集上的状态计算

    计算返回一个值及新状态。所有映射均保持指定相等。选定强度及诱导的
    Applicative 都是显式值，导入本模块不自动选择模型实例。 *)

(** Map the value returned by a stateful computation,
    preserving its state. *)

(** 映射状态计算返回的值，保持其状态。 *)

Program Definition state_map {R X Y : SetC} (f : X →r Y)
  : (R →S (X ×S R)) →r (R →S (Y ×S R))
  := MakeFunS_resp
    {|resp_func k := MakeFunS_resp {|resp_func r := (f (fst (k r)), snd (k r))|}
    |}.
Next Obligation.
  intros r r' H. cbn in *. pose proof (func_proper k r r' H) as K.
  destruct (k r) as [x s], (k r') as [x' s']. cbn in K |-.
  destruct K as [Hx Hs].
  split; [apply func_proper; exact Hx | exact Hs].
Defined.
Next Obligation.
  intros k k' H r. cbn in *. specialize (H r).
  destruct (k r) as [x s], (k' r) as [x' s']. cbn in H |-.
  destruct H as [Hx Hs].
  split; [apply func_proper; exact Hx | exact Hs].
Defined.

(** Mapping respects equality of the ordinary value maps. *)

(** 状态映射保持通常值映射的相等。 *)

Global Instance state_map_proper {R X Y : SetC}
  : Proper (carrier_equiv (X →S Y) ==>
      carrier_equiv ((R →S (X ×S R)) →S (R →S (Y ×S R))))
      (@state_map R X Y).
Proof.
  intros f g H k r. split; [exact (H (fst (k r))) | reflexivity].
Defined.

(** Mapping the identity preserves the entire state computation. *)

(** 映射恒等函数保持整个状态计算。 *)

Lemma state_map_id {R X : SetC}
  : @state_map R X X (id_resp (X := X)) ≈S id_resp.
Proof. intros k r. cbn. destruct (k r). split; reflexivity. Defined.

(** Successive value maps compose without changing the state. *)

(** 连续的值映射可复合，且不改变状态。 *)

Lemma state_map_comp {R X Y Z : SetC} (f : Y →r Z) (g : X →r Y)
  : @state_map R X Z (f ∘r g) ≈S (state_map f ∘r state_map g).
Proof. intros k r. split; reflexivity. Defined.

(** The state carrier and equality levels remain separate. Function-space
    equality requires both to fit in the ambient equality level, which may
    be strictly below the ambient carrier level. The following interfaces
    keep the two ambient levels explicit. *)

(** 状态载体与相等层级保持独立。函数空间相等要求两者均不超过所在广集的相等
    层级，而后者可严格小于载体层级。以下接口显式保留这两个所在层级。 *)

Program Definition StateF@{r e u p +} (R : SetC@{r e})
  : Fct (SetCat@{u p _ _}) (SetCat@{u p _ _})
  := MakeFct
    {|fobj X := R →S (X ×S R)
    ; fmap X Y f := state_map f
    ; isFct :=
        {|fmap_proper X Y := state_map_proper
        ; fmap_id X := state_map_id
        ; fmap_comp X Y Z f g := state_map_comp f g
        |}
    |}.

(** Return a value without changing the state. *)

(** 返回一个值，不改变状态。 *)

Program Definition state_pure (R X : SetC)
  : X →r (R →S (X ×S R))
  := MakeFunS_resp {|resp_func x := MakeFunS_resp {|resp_func r := (x, r)|}|}.
Next Obligation. intros r r' H. split; [reflexivity | exact H]. Defined.
Next Obligation. intros x x' H r. split; [exact H | reflexivity]. Defined.

(** Flatten two stateful layers, passing
    the outer state to the inner one. *)

(** 压平两层状态计算，将外层状态传入内层。 *)

Program Definition state_join (R X : SetC)
  : (R →S ((R →S (X ×S R)) ×S R)) →r (R →S (X ×S R))
  := MakeFunS_resp
    {|resp_func k := MakeFunS_resp {|resp_func r := fst (k r) (snd (k r))|}
    |}.
Next Obligation.
  intros r r' H. cbn in *. pose proof (func_proper k r r' H) as K.
  destruct (k r) as [v s], (k r') as [v' s']. cbn in K |-.
  destruct K as [Hv Hs]. transitivity (v' s).
  - exact (Hv s).
  - exact (func_proper v' s s' Hs).
Defined.
Next Obligation.
  intros k k' H r. cbn in *. specialize (H r).
  destruct (k r) as [v s], (k' r) as [v' s']. cbn in H |-.
  destruct H as [Hv Hs]. transitivity (v' s).
  - exact (Hv s).
  - exact (func_proper v' s s' Hs).
Defined.

(** Stateful return is natural in its ordinary result type. *)

(** 状态返回在通常结果类型上自然。 *)

Program Definition StatePureN@{r e u p +} (R : SetC@{r e})
  : IdF ⇒ StateF@{r e u p _} R
  := MakeNat {|nt X := state_pure R X|} {|nat_naturality := _|}.
Next Obligation. intros x r. split; reflexivity. Qed.

(** Stateful flattening is natural in its ordinary result type. *)

(** 状态压平在通常结果类型上自然。 *)

Program Definition StateJoinN@{r e u p +} (R : SetC@{r e})
  : (StateF@{r e u p _} R ∘F
      StateF R) ⇒ StateF R
  := MakeNat {|nt X := state_join R X|} {|nat_naturality := _|}.
Next Obligation. intros k r. split; reflexivity. Qed.

(** Explicitly choose the ordinary state monad. *)

(** 显式选择普通状态 Monad。 *)

Program Definition StateM@{r e u p +} (R : SetC@{r e})
  : Monad (SetCat@{u p _ _})
  := MakeMonad (StateF R)
    {|monad_unit := StatePureN R
    ; monad_mul := StateJoinN R
    ; isMonad :=
        {|monad_unit_l_component := _
        ; monad_unit_r_component := _
        ; monad_assoc_component := _
        |}
    |}.
Next Obligation. intros k r. reflexivity. Qed.
Next Obligation.
  intros k r. change (R →r (X ×S R)) in k.
  change (@carrier_equiv (X ×S R) (fst (k r), snd (k r)) (k r)).
  destruct (k r). split; reflexivity.
Qed.
Next Obligation. intros k r. reflexivity. Qed.

(** Carry an ordinary context value through a stateful computation. *)

(** 将通常上下文值穿过状态计算。 *)

Program Definition state_strength (R X Y : SetC)
  : (X ×S (R →S (Y ×S R))) →r (R →S ((X ×S Y) ×S R))
  := MakeFunS_resp
    {|resp_func p := MakeFunS_resp
        {|resp_func r := ((fst p, fst (snd p r)), snd (snd p r))|}
    |}.
Next Obligation.
  intros r r' H. cbn in *.
  pose proof (@func_proper _ _ (snd p) r r' H) as K.
  destruct (snd p r) as [y s], (snd p r') as [y' s']. cbn in K |-.
  destruct K as [Hy Hs].
  split; [split; [reflexivity | exact Hy] | exact Hs].
Defined.
Next Obligation.
  intros [x k] [x' k'] [Hx Hk] r. cbn in *. specialize (Hk r).
  destruct (k r) as [y s], (k' r) as [y' s']. cbn in Hk |-.
  destruct Hk as [Hy Hs].
  split; [split; [exact Hx | exact Hy] | exact Hs].
Defined.

(** Stateful strength is natural in both context and result. *)

(** 状态强度在上下文及结果上均自然。 *)

Program Definition StateStrengthN@{r e u p +} (R : SetC@{r e})
  : (tensorF (C := SetCat@{u p _ _}) ∘F
      (IdF ×F StateF@{r e u p _} R)) ⇒
      (StateF R ∘F tensorF (C := SetCat@{u p _ _}))
  := MakeNat
    {|nt p := state_strength R (fst p) (snd p)|}
    {|nat_naturality := _|}.
Next Obligation.
  destruct X as [X1 X2], Y as [Y1 Y2], f as [f g].
  intros [x k] r. cbn.
  split; [split; reflexivity | reflexivity].
Qed.

(** Explicitly choose coherent strength for the state functor. *)

(** 显式选择状态函子的相干强度。 *)

Program Definition StateStrength@{r e u p +} (R : SetC@{r e})
  : HasStrength (C := SetCat@{u p _ _}) (StateF R)
  :=
  {|strengthN := StateStrengthN R
  |}.
Next Obligation.
  intros [[] k] r. cbn. destruct (k r). split; reflexivity.
Defined.
Next Obligation.
  intros [[x y] k] r. cbn.
  split;
    [split; [reflexivity | split; reflexivity] |
    reflexivity].
Defined.

(** Return and flattening preserve this chosen state strength. *)

(** 返回及压平保持此选定状态强度。 *)

Program Definition StateStrongM@{r e u p +} (R : SetC@{r e})
  : StrongMonad (SetCat@{u p _ _})
  := StrongMonadOfMonad (StateM R) (StateStrength R)
    {|strongmonad_unit := _
    ; strongmonad_mul := _
    |}.
Next Obligation.
  intros [x y] r. cbn. split; [split; reflexivity | reflexivity].
Qed.
Next Obligation.
  intros [x k] r. cbn. split; [split; reflexivity | reflexivity].
Qed.

(** Derive the lawful state Applicative using the general conversion.
    This sequences the left state transition before the right. *)

(** 通过一般转换导出带定律的状态 Applicative；
    先运行左状态转移，再运行右侧。 *)

Definition StateA@{r e u p +} (R : SetC@{r e})
  : Applicative (SetCat@{u p _ _})
  := MonadA (StateStrongM R).

(** Derive the state Arrow from the same chosen strong Monad. Its
    context action is inherited from the general monoidal construction. *)

(** 从同一个选定强 Monad 导出状态 Arrow，上下文作用继承自一般幺半构造。 *)

Definition StateArrow@{r e u p +} (R : SetC@{r e})
  : Arrow (SetCat@{u p _ _}) (KleisliCat (StateM R))
  := KleisliArrow (StateStrongM R).

(** Extend the same state Arrow by dynamic application, at the common
    native Hom carrier/equality bound. This is an explicit model value;
    importing it selects no instance. *)

(** 在共同原生 Hom 载体／相等界上，为同一个状态 Arrow 增加动态应用。这是显式
    模型值，导入不会选取实例。 *)

Definition StateArrowApply@{r e u +} (R : SetC@{r e})
  : ArrowApply (KleisliCat (StateM@{r e u u _ _ _} R))
  := KleisliArrowApply (StateStrongM R).

(** ** When Do State Updates Commute?

    Two constant writes observe the last state. Conversely, if all states
    are equivalent, respectfulness makes each result independent of which
    state it receives. *)

(** ** 状态更新何时交换？

    连续两次写入常值只留下最后的状态。反过来，若所有状态等价，保相等性
    保证每个计算的结果与传入的状态无关。 *)

(** Replace the state and return the unique ordinary value. *)

(** 替换状态并返回唯一的普通值。 *)

Definition state_put {R : SetC} (s : R)
  : R →r (UnitS ×S R)
  := const_resp R (Y := UnitS ×S R) (tt, s).

(** Reversing two writes leaves the first state instead of the second. *)

(** 反转两次写入的次序，最终留下第一次写入的状态。 *)

Lemma state_comm_eq@{r e u p +} {R : SetC@{r e}}
    `{H : !IsCommMonad (C := SetCat@{u p _ _}) (StateStrongM R)}
    (s t : R)
  : s ≈S t.
Proof.
  pose proof (monad_pair_comm (M := StateStrongM R) UnitS UnitS
    (state_put s, state_put t) s) as E.
  exact (snd E).
Qed.

(** This direction requires no chosen initial state. *)

(** 这一方向不要求选定初始状态。 *)

Program Definition StateStrongM_IsCommMonad@{r e u p +} (R : SetC@{r e})
    (H : ∀ s t : R, s ≈S t)
  : IsCommMonad (C := SetCat@{u p _ _}) (StateStrongM R)
  := {|monad_pair_comm := _|}.
Next Obligation.
  intros [f g] s. split; [split | apply H].
  - change (fst (f (snd (g s))) ≈S fst (f s)).
    pose proof (@func_proper _ _ f (snd (g s)) s (H _ _)) as E.
    destruct (f (snd (g s))), (f s). exact (fst E).
  - change (fst (g s) ≈S fst (g (snd (f s)))).
    pose proof (@func_proper _ _ g s (snd (f s)) (H _ _)) as E.
    destruct (g s), (g (snd (f s))). exact (fst E).
Qed.

(** ** Central State Computations

    Test a computation against constant writes. The result cannot depend
    on the incoming state and the computation must leave it unchanged.
    A chosen state then lets us extract a pure representative. *)

(** ** 中心状态计算

    用常值写入检验计算。结果不能依赖初态，计算也必须保持状态。
    选定一个状态后即可提取纯映射代表。 *)

Section StateCenter.
Universes r e u p.
Context {R : SetC@{r e}}.
Let A := StateArrow@{r e u p _ _ _ _} R.
Let D := FreydPremonoidal A.

Lemma state_central_run {X Y : SetC@{u p}}
    (f : Hom[D] X Y) (H : is_central f) (x : X) (s t : R)
  : fst (f x t) ≈S fst (f x s) ∧ snd (f x t) ≈S t.
Proof.
  pose (put := (const[UnitS] (state_put t) : Hom[D] UnitS UnitS)).
  pose proof (fst (H UnitS UnitS put) (x, tt) s) as E.
  exact (fst (fst E), snd E).
Qed.

(** Run the computation at the chosen state and forget its final state. *)

(** 在选定状态运行计算并忘掉终态。 *)

Program Definition state_value (s : R) {X Y : SetC@{u p}}
    (f : Hom[D] X Y) : X →r Y
  := MakeFunS_resp {|resp_func x := fst (f x s)|}.
Next Obligation.
  intros x y E. pose proof (@func_proper _ _ f x y E s) as H.
  destruct (f x s), (f y s). exact (fst H).
Defined.

(** On an inhabited state space, the pure functor is fully faithful
    into the center. Its selected preimage computes by evaluation. *)

(** 状态空间有选定元素时，纯函子到中心完全忠实。选定原像通过求值计算。 *)

Definition state_center_fully_faithful (s : R)
  : is_fully_faithful (FreydCenterF A).
Proof.
  split.
  - intros X Y g. exists (state_value s g.1).
    intros x t. symmetry. pose proof (state_central_run g.1 g.2 x s t) as E.
    change (g.1 x t ≈S ((fst (g.1 x s), t) : Y ×S R)).
    destruct (g.1 x t). exact E.
  - intros X Y f g E x. exact (fst (E x s)).
Defined.

End StateCenter.
