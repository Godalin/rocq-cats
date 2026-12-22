From Cats Require Export
  Algebra.Group.Core.

#[local]
Open Scope algebra_scope.

(** * Solving Multiplication Equations

    In a group, a product and either factor determine the other.
    The solutions of [a ⋅ x ≈S b] and [x ⋅ a ≈S b] are [a⁻¹ ⋅ b]
    and [b ⋅ a⁻¹], respectively. They use the inverse stored by
    %\coqref{Cats.Algebra.Group.Core.Group}{%[Group]%}%.
    No commutativity, native equality or choice principle is needed.

    The two arrows below are actual respectful functions on the same set
    [G]. Their composites equal the identity pointwise, by associativity
    and the two inverse laws. Thus multiplying by [a] is reversible even
    when [G] is not commutative. The forward map is
    %\coqref{Cats.Algebra.Magma.Core.bop l resp}
    {%[(a ⋅−)]%}%; its inverse is
    %\coqref{Cats.Algebra.Group.Equation.bop l solve resp}
    {%[bop_l_solve_resp]%}% below.

    For a later equation [p ⋅ q ≈S r ⋅ s], fixing three labels reduces
    solving for the fourth to one of these two equations. This algebraic
    step alone does not give a compatible family of faces. *)

(** * 求解乘法方程

    在群中，已知乘积和一个因子即可确定另一个。[a ⋅ x ≈S b] 与
    [x ⋅ a ≈S b] 的选定解分别为 [a⁻¹ ⋅ b] 与 [b ⋅ a⁻¹]，复用
    %\coqref{Cats.Algebra.Group.Core.Group}{%[Group]%}% 已保存的逆运算，
    不需要交换律、原生相等或选择原理。

    图中两条箭头是广集 [G] 上的保相等函数。由结合律和两条逆律，
    它们的复合逐点等于恒等函数。因此，即使 [G] 不交换，乘以 [a] 也可逆。
    正向映射为 %\coqref{Cats.Algebra.Magma.Core.bop l resp}
    {%[(a ⋅−)]%}%，逆映射为下方的
    %\coqref{Cats.Algebra.Group.Equation.bop l solve resp}
    {%[bop_l_solve_resp]%}%。

    对方程 [p ⋅ q ≈S r ⋅ s]，固定三个标签后，求第四个就归结为
    这两类方程之一。这一步代数求解本身尚未构造相容的单纯形面族。 *)

(** @lang both
%\begin{center}
\begin{tikzcd}[column sep=huge]
G \arrow[r,shift left=1,"{x\mapsto a\cdot x}"] &
G \arrow[l,shift left=1,"{y\mapsto a^{-1}\cdot y}"]
\end{tikzcd}
\end{center}%
*)

(** ** Cancellation and Selected Solutions

    Fix a setoid [G] with its chosen group structure. Cancellation
    and uniqueness use the equality of [G], and
    solution witnesses stay in [Type]. *)

(** ** 消去律与选定解

    固定带选定群结构的广集 [G]。消去与唯一性使用 [G] 的相等，解的见证
    保留在 [Type] 中。 *)

Section Cancellation.
Context {G : SetC} `{hasMagma : !HasMagma G}
  `{!IsSemigroup G} `{!HasUnit G} `{!HasInv G}.

(** Cancel a fixed left factor by multiplying
    with its selected inverse. *)

(** 乘以选定的逆，消去固定的左因子。 *)

Lemma cancel_l (a x y : G)
    (H : bop a x ≈S bop a y)
  : x ≈S y.
Proof.
  transitivity (bop (inv a) (bop a x)).
  - symmetry. rewrite <- assoc, inv_l, unit_l.
    reflexivity.
  - rewrite H, <- assoc, inv_l, unit_l. reflexivity.
Defined.

(** Cancel a fixed right factor; no exchange of factors is used. *)

(** 消去固定的右因子，不交换因子。 *)

Lemma cancel_r (a x y : G)
    (H : bop x a ≈S bop y a)
  : x ≈S y.
Proof.
  transitivity (bop (bop x a) (inv a)).
  - symmetry. rewrite assoc, inv_r, unit_r.
    reflexivity.
  - rewrite H, assoc, inv_r, unit_r. reflexivity.
Defined.

End Cancellation.

(** Fix a group to package the selected solutions as maps. *)

(** 固定一个群，将选定解打包成映射。 *)

Section Equations.
Context {G : Group}.

(** The inverse on the left gives an actual
    solution of left multiplication. *)

(** 在左侧乘以逆，给出左乘方程的实际解。 *)

Lemma bop_l_solution (a b : G)
  : a ⋅ (a⁻¹ ⋅ b) ≈S b.
Proof.
  rewrite <- assoc, inv_r, unit_l. reflexivity.
Defined.

(** The inverse on the right solves right multiplication. *)

(** 在右侧乘以逆，解出右乘方程。 *)

Lemma bop_r_solution (a b : G)
  : (b ⋅ a⁻¹) ⋅ a ≈S b.
Proof.
  rewrite assoc, inv_l, unit_r. reflexivity.
Defined.

(** Select the left-multiplication solution, its equation and its full
    uniqueness property. The first projection computes to [a⁻¹ ⋅ b]. *)

(** 选取左乘方程的解、方程见证及完整唯一性；
    第一投影计算为 [a⁻¹ ⋅ b]。 *)

Definition GroupBopLSolution (a b : G)
  : ∃ x : G, is_unique (R := carrier_equiv G) (λ x, a ⋅ x ≈S b) x.
Proof.
  exists (a⁻¹ ⋅ b).
  refine {|this := _
          ; that := _
          |}.
  - apply bop_l_solution.
  - intros x H. apply (cancel_l a).
    rewrite H. symmetry. apply bop_l_solution.
Defined.

(** Select the right-multiplication solution in the same specified
    equality. Its first projection computes to [b ⋅ a⁻¹]. *)

(** 在同一指定相等中选取右乘方程的解；第一投影计算为 [b ⋅ a⁻¹]。 *)

Definition GroupBopRSolution (a b : G)
  : ∃ x : G, is_unique (R := carrier_equiv G) (λ x, x ⋅ a ≈S b) x.
Proof.
  exists (b ⋅ a⁻¹).
  refine {|this := _
          ; that := _
          |}.
  - apply bop_r_solution.
  - intros x H. apply (cancel_r a).
    rewrite H. symmetry. apply bop_r_solution.
Defined.

(** Varying the right-hand side preserves its equality. The selected
    inverse of the fixed factor is reused, rather
    than selected again. *)

(** 改变方程右端保持其相等；复用固定因子已选定的逆，不重新作选择。 *)

#[program]
Definition bop_l_solve_resp (a : G)
  : G →r G
  := MakeFunS_resp {|resp_func b := (GroupBopLSolution a b).1|}.
Next Obligation.
  intros b c H. cbn. rewrite H. reflexivity.
Defined.

(** Respectful solution map for a fixed right factor. *)

(** 固定右因子时的保相等求解映射。 *)

#[program]
Definition bop_r_solve_resp (a : G)
  : G →r G
  := MakeFunS_resp {|resp_func b := (GroupBopRSolution a b).1|}.
Next Obligation.
  intros b c H. cbn. rewrite H. reflexivity.
Defined.

(** Changing the fixed left factor also preserves the solution map. *)

(** 改变固定左因子也保持求解映射的相等。 *)

#[global]
Instance bop_l_solve_proper
  : Proper (carrier_equiv G ==> FunEq) bop_l_solve_resp.
Proof.
  intros a a' H b. cbn. rewrite H. reflexivity.
Defined.

(** Changing the fixed right factor preserves the right-solution map. *)

(** 改变固定右因子保持右乘求解映射的相等。 *)

#[global]
Instance bop_r_solve_proper
  : Proper (carrier_equiv G ==> FunEq) bop_r_solve_resp.
Proof.
  intros a a' H b. cbn. rewrite H. reflexivity.
Defined.

(** Multiplying the selected left solution
    recovers the right-hand side. *)

(** 对选定左乘解作乘法，恢复方程右端。 *)

Lemma bop_l_solve_β (a : G)
  : (a ⋅−) ∘r bop_l_solve_resp a ≈f id_resp.
Proof. intro b. exact (this (GroupBopLSolution a b).2). Defined.

(** Solving after left multiplication recovers
    the input, by uniqueness. *)

(** 由唯一性，先左乘再求解即可恢复输入。 *)

Lemma bop_l_solve_η (a : G)
  : bop_l_solve_resp a ∘r (a ⋅−) ≈f id_resp.
Proof.
  intro x. symmetry.
  apply (that (GroupBopLSolution a (a ⋅ x)).2 x).
  reflexivity.
Defined.

(** The right-multiplication solution has the same evaluation law. *)

(** 右乘方程的解满足同样的求值律。 *)

Lemma bop_r_solve_β (a : G)
  : (−⋅ a) ∘r bop_r_solve_resp a ≈f id_resp.
Proof. intro b. exact (this (GroupBopRSolution a b).2). Defined.

(** Uniqueness also gives the right-multiplication round trip. *)

(** 唯一性也给出右乘情形的往返律。 *)

Lemma bop_r_solve_η (a : G)
  : bop_r_solve_resp a ∘r (−⋅ a) ≈f id_resp.
Proof.
  intro x. symmetry.
  apply (that (GroupBopRSolution a (x ⋅ a)).2 x).
  reflexivity.
Defined.

End Equations.
