From Cats.Set.Closure Require Export Core.
From Cats Require Import
  Cat.Preorder
  Cat.Induced
  Cat.Adjunction
  Cat.Monad.Adjunction.

(** * Closure as a Preorder Reflection

    Closed objects form an induced full category of the preorder category.
    Closure is left adjoint to its inclusion. Hom equality identifies
    parallel comparisons, while their Type-valued witnesses remain available;
    no proof irrelevance or equality of functions is required. *)

(** * 作为预序反射的闭包

    闭对象组成预序范畴的诱导全子范畴，闭包是其包含函子的左伴随。Hom 相等
    识别平行比较，但 Type 值见证仍可使用；不需要证明无关性或函数相等。 *)

Local Open Scope cat_scope.
Local Open Scope monad_scope.

(** ** Reflection into Closed Objects

    Fix a preorder [R] and a closure operator [c]. Form the category of closed
    objects and its full inclusion, then derive the reflection adjunction and
    associated monad. *)

(** ** 到闭对象的反射

    固定预序 [R] 及闭包算子 [c]，构造闭对象范畴及其全包含，再导出反射伴随和相应单子。 *)

Section Reflection.

Context {X : Type} {R : crelation X} `{HR : !PreOrder R}.
Context (c : Clos R).

(** Objects retain a value and its closedness witness. Homs are exactly
    ambient comparisons; no equality of the stored closedness proofs enters
    the construction. *)

(** 对象保留值与闭性见证，Hom 原样取环境中的比较；构造不使用所存闭性证明
    之间的相等。 *)

Definition ClosedCat
  : Cat
  := @InducedCat (PreorderThinCat R) (∃ x, is_closed c x) (λ x, x.1).

(** The full inclusion forgets only the chosen closedness witness. *)

(** 全包含只忘去选定闭性见证。 *)

Definition ClosedInclusionF
  : Fct ClosedCat (PreorderThinCat R)
  := @InducedInclusionF (PreorderThinCat R)
      (∃ x, is_closed c x) (λ x, x.1).

(** Full faithfulness is inherited from the general induced-category
    construction, rather than proved again for this particular predicate. *)

(** 全忠实性继承自一般诱导范畴构造，不为此特定谓词重复证明。 *)

Definition closed_inclusion_fully_faithful
  : is_fully_faithful ClosedInclusionF
  := @induced_inclusion_fully_faithful (PreorderThinCat R)
      (∃ x, is_closed c x) (λ x, x.1).

(** The reflector chooses [c x] with its flattening witness. Its arrow map
    is precisely monotonicity of closure. *)

(** 反射函子选取 [c x] 及其压平见证，箭头映射恰好就是闭包的单调性。 *)

Program Definition ClosF
  : Fct (PreorderThinCat R) ClosedCat
  := MakeFct
    {|fobj x := (c x; closure_closed c x)
    ; fmap x y h := closure_monotone c h
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. repeat intro; exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.

(** The forward hom map restricts along inflation. Its endpoint is a
    closed object, but restriction does not need its closedness witness. *)

(** 正向 Hom 映射沿扩张限制。终点是闭对象，但限制不需要其闭性见证。 *)

Program Definition closure_adjunct_resp (x : X) (y : ClosedCat)
  : @HomSet ClosedCat (ClosF x) y →r
      @HomSet (PreorderThinCat R) x (ClosedInclusionF y)
  := MakeFunS_resp {|resp_func h := closure_restrict c h|}.
Next Obligation. repeat intro; exact tt. Qed.

(** The reverse hom map extends to a closed target using its stored witness.
    Both maps compute with the original comparison data. *)

(** 反向 Hom 映射使用所存见证延拓到闭目标；两个映射都用原始比较数据计算。 *)

Program Definition closure_unadjunct_resp (x : X) (y : ClosedCat)
  : @HomSet (PreorderThinCat R) x (ClosedInclusionF y) →r
      @HomSet ClosedCat (ClosF x) y
  := MakeFunS_resp {|resp_func h := closure_extend c y.2 h|}.
Next Obligation. repeat intro; exact tt. Qed.

(** The least-extension correspondence assembles the existing adjunction
    interface. Inverse and naturality laws use specified thin hom equality,
    not native equations between comparison witnesses. *)

(** 最小扩张对应组装已有伴随接口。互逆律与自然性使用指定的薄 Hom 相等，
    不要求比较见证之间的原生等式。 *)

Definition ClosAdj
  : ClosF ⊣ ClosedInclusionF.
Proof.
  refine (AdjOfHom ClosF ClosedInclusionF
    closure_adjunct_resp closure_unadjunct_resp _ _ _ _);
    repeat intro; exact tt.
Defined.

(** Reuse the general adjunction-to-monad construction. No second collection
    of unit, multiplication or monad-law proofs is chosen here. *)

(** 复用一般的伴随到 Monad 构造，不另选单位、乘法或 Monad 定律证明。 *)

Definition ClosMonad
  : Monad (PreorderThinCat R)
  := AdjMonad ClosAdj.

(** Its multiplication is invertible in the specified hom equality. The
    inverse is inflation at the closed extension, so this is an idempotent
    monad without native equality of the iterated closure objects. *)

(** 乘法在指定 Hom 相等下可逆，逆为闭扩张处的扩张见证。因此所得 Monad
    幂等，无须反复闭包对象之间的原生相等。 *)

Definition closure_monad_mul_iso (x : X)
  : @is_iso (PreorderThinCat R) _ _ (μ[ClosMonad] x).
Proof.
  exists (closure_inflate c (c x)). split; exact tt.
Defined.

End Reflection.

(** ** Reading a Monad as a Closure

    On a preorder category, the action on arrows is monotonicity, the
    unit is inflation, and multiplication is flattening. Thinness also
    makes the component of the unit at each image a two-sided inverse
    to multiplication. *)

(** ** 把单子读作闭包

    在预序范畴上，态射作用给出单调性，单位给出扩张，乘法给出压平。
    由薄性，每个像对象处的单位分量也是乘法分量的双侧逆。 *)

Section MonadClosure.
Universes x r p l.
Context {X : Type@{x}} {R : crelation@{x r} X} `{!PreOrder R}.
Let C := PreorderThinCatAt@{x r p l} R.
Context (M : Monad C).

Definition ClosOfMonad : Clos R
  := MakeClos (λ x, M x)
       {|closure_monotone x y h := fmap M (X := x) (Y := y) h
       ; closure_inflate x := η[M] x
       ; closure_flatten x := μ[M] x
       |}.

Definition preorder_monad_mul_iso (x : X)
  : @is_iso C _ _ (μ[M] x).
Proof.
  exists (η[M] (M x)). split; exact tt.
Defined.

End MonadClosure.
