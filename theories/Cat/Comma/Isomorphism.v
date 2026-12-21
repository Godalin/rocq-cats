From Cats Require Export
  Cat.Comma.Core.
From Cats Require Import
  Cat.Isomorphism.

(** * Componentwise Isomorphisms in Comma Categories

    A commuting square is invertible exactly when both side maps are
    invertible. Its inverse retains the supplied component inverses;
    generic inverse-square transport supplies its commutativity law.
    No faithfulness, fullness or chosen limits are required. *)

(** * 逗号范畴中的逐分量同构

    交换方形可逆当且仅当两条侧边均可逆。其逆保留给定的分量逆，交换律由
    一般的逆方形运输提供；不要求忠实性、满性或选定极限。 *)

(** ** Inverting a Supplied Square

    Fix two functors into a common category and one comma morphism.
    Keep each category's object, Hom and equality bounds independent.
    The inverse data are explicit inputs, not typeclass choices. *)

(** ** 反转给定方形

    固定两个取值于共同范畴的函子及一个逗号态射，保持各范畴的对象、Hom 与
    相等界限独立。逆数据作为显式输入，而非类型类选择。 *)

Section CommaIsomorphism.
Context {A B C : Cat} {F : Fct A C} {G : Fct B C}.
Context {X Y : F ↓C G} (f : Hom X Y).

(** The inverse square uses precisely the given left and right inverses.
    Its law follows by applying the functors to the two inverse pairs. *)

(** 逆方形恰好使用给定的左右逆；将函子作用于两对逆，便得到所需交换律。 *)

Program Definition comma_inv
    (left : is_iso (comma_left f)) (right : is_iso (comma_right f))
  : Hom Y X
  :=
  {|CommaHom_commaSides :=
    {|comma_left := left.1
    ; comma_right := right.1
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation.
  exact (iso_square_inv
    (fmap F (comma_left f); fct_is_iso F (comma_left f) left)
    (fmap G (comma_right f); fct_is_iso G (comma_right f) right)
    (comma_arrow X) (comma_arrow Y) (comma_comm f)).
Qed.

(** Both inverse equations are the original side equations, paired by
    comma Hom equality. No commutativity witnesses are compared. *)

(** 两条互逆方程就是原侧边方程，按逗号 Hom 相等配对；不比较交换性见证。 *)

Lemma comma_inv_l
    (left : is_iso (comma_left f)) (right : is_iso (comma_right f))
  : comma_inv left right ∘ f ≈ id[X].
Proof. split; [exact (fst left.2) | exact (fst right.2)]. Qed.

(** The other order likewise retains the specified component equations. *)

(** 另一复合次序同样保留指定的分量方程。 *)

Lemma comma_inv_r
    (left : is_iso (comma_left f)) (right : is_iso (comma_right f))
  : f ∘ comma_inv left right ≈ id[Y].
Proof. split; [exact (snd left.2) | exact (snd right.2)]. Qed.

(** Package the constructed inverse without replacing either chosen map. *)

(** 打包已构造的逆，不替换任一选定映射。 *)

Definition comma_is_iso
    (left : is_iso (comma_left f)) (right : is_iso (comma_right f))
  : is_iso f
  := (comma_inv left right; (comma_inv_l left right, comma_inv_r left right)).

(** The projection functors read the two components of a supplied inverse.
    They need no new inverse choice or assumption on the functors. *)

(** 投影函子读取所给逆的两个分量，无须新的逆选择或对函子增加假设。 *)

Definition comma_iso_components (inverse : is_iso f)
  : is_iso (comma_left f) ∧ is_iso (comma_right f)
  := (fct_is_iso (CommaLeftF F G) f inverse,
      fct_is_iso (CommaRightF F G) f inverse).

(** The two constructive directions characterize invertibility. Reading
    either direction preserves computational inverse witnesses. *)

(** 两个构造性方向刻画可逆性；读取任一方向均保留可计算的逆见证。 *)

Definition comma_iso_iff
  : is_iso f ↔ is_iso (comma_left f) ∧ is_iso (comma_right f)
  := (comma_iso_components, λ sides, comma_is_iso (fst sides) (snd sides)).

End CommaIsomorphism.
