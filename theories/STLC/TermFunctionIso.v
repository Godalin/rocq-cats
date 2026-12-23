From Cats Require Import
  STLC.TermFunctionMap
  STLC.TermPresheaf
  STLC.Category
  Cat.Core
  Cat.Natural
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.

(** * Function Maps of Given Syntax Isomorphisms *)

(** * 给定语法同构的函数映射 *)

(** ** Retaining the chosen inverse maps

    Fix the existing term presheaves at the common Hom bound. Two-sided
    mapping preserves explicitly supplied natural isomorphisms by its
    accepted identity/composition laws. The inverse below reads the given
    inverse components; it does not choose defaults or equate witnesses. *)

(** ** 保留选定逆映射

    固定共同 Hom 界的已有项预层。双边映射由已接收恒等/复合律保持显式给定
    自然同构。下方的逆读取所给逆分量，不选择默认值，也不比较见证相等。 *)

Section TermFunctionIso.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.

(** Use the actual specified inverse of each input isomorphism. *)

(** 使用每个输入同构实际指定的逆。 *)

Definition TermFunctionInverseN (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : P (ty_arr D V) ⇒ P (ty_arr A U)
  := TermFunctionMapN D A V U (InvN d.1 d.2) (InvN g.1 g.2).

(** Applying the stored inverse after the forward map gives the first
    specified inverse path, using argument contravariance and result covariance. *)

(** 存储逆在正向之后给出第一条指定逆路径，使用参数反变与结果协变。 *)

Lemma term_function_inverse_l (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : (TermFunctionInverseN A D U V d g ∘Nv TermFunctionMapN A D U V d.1 g.1) ≈N IdN.
Proof.
  transitivity (TermFunctionMapN A A U U
    (d.1 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv g.1)).
  - symmetry. exact (term_function_map_comp A D A U V U
      d.1 (InvN d.1 d.2) g.1 (InvN g.1 g.2)).
  - transitivity (TermFunctionMapN A A U U IdN IdN).
    + apply term_function_map_proper; intros Γ;
        [exact (snd (d.2 Γ).2) | exact (fst (g.2 Γ).2)].
    + exact (term_function_map_id A U).
Qed.

(** The opposite path uses the other original inverse equations. *)

(** 反向路径使用另外两条原逆方程。 *)

Lemma term_function_inverse_r (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : (TermFunctionMapN A D U V d.1 g.1 ∘Nv TermFunctionInverseN A D U V d g) ≈N IdN.
Proof.
  transitivity (TermFunctionMapN D D V V
    (InvN d.1 d.2 ∘Nv d.1) (g.1 ∘Nv InvN g.1 g.2)).
  - symmetry. exact (term_function_map_comp D A D V U V
      (InvN d.1 d.2) d.1 (InvN g.1 g.2) g.1).
  - transitivity (TermFunctionMapN D D V V IdN IdN).
    + apply term_function_map_proper; intros Γ;
        [exact (fst (d.2 Γ).2) | exact (snd (g.2 Γ).2)].
    + exact (term_function_map_id D V).
Qed.

(** Bundle the original forward operation with exactly the inverse above.
    Inverse paths are proof-only; the saved inverse remains transparent. *)

(** 将原正向运算与上方确切的逆打包。逆路径只作证明，存储逆保持透明。 *)

Definition TermFunctionNatIso (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : P (ty_arr A U) ≅N P (ty_arr D V).
Proof.
  exists (TermFunctionMapN A D U V d.1 g.1).
  intros Γ. exists (TermFunctionInverseN A D U V d g Γ). split.
  - exact (term_function_inverse_l A D U V d g Γ).
  - exact (term_function_inverse_r A D U V d g Γ).
Defined.

(** Selected inverse maps of two successive changes compose in the reverse
    direction. The comparison retains both displayed chosen inverses and
    uses the accepted two-sided composition law, not record equality. *)

(** 两次相继变换的选定逆按反向复合。比较保留所示两个选定逆，使用已接收
    双边复合律，而非记录相等。 *)

Lemma term_function_inverse_comp (A D E U V W : Ty B)
    (d : P D ≅N P A) (j : P E ≅N P D) (g : P U ≅N P V) (h : P V ≅N P W)
  : (TermFunctionInverseN A D U V d g ∘Nv TermFunctionInverseN D E V W j h) ≈N
      TermFunctionMapN E A W U
        (InvN j.1 j.2 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv InvN h.1 h.2).
Proof.
  symmetry. exact (term_function_map_comp E D A W V U
    (InvN j.1 j.2) (InvN d.1 d.2) (InvN h.1 h.2) (InvN g.1 g.2)).
Qed.

End TermFunctionIso.
