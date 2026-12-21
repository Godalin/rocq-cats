From Cats Require Export
  Cat.Comma.Change.
From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Comma.Isomorphism.

(** * Invertible Right Boundaries

    Changing the right interpretation by a natural isomorphism induces
    an equivalence of comma categories. Reuse diagram change and the
    componentwise comma isomorphism criterion; no objects are reselected. *)

(** * 可逆右边界

    用自然同构更换右解释函子，诱导逗号范畴的等价。复用图式变化与逐分量
    逗号同构判据，不重新选择对象。 *)

(** ** Fixed Endpoint Categories

    Fix the left interpretation and a natural right boundary. The forward
    functor needs no inverse, limit or chosen categorical structure. *)

(** ** 固定端点范畴

    固定左解释及自然右边界。正向函子不需要逆、极限或选定范畴结构。 *)

Section RightBoundary.
Context {A B C : Cat} (F : Fct A C) {G G' : Fct B C}.
Context (β : G ⇒ G').

(** Keep the given components at the right boundary. *)

(** 在右边界保留给定分量。 *)

Program Definition CommaRightBoundaryN : (IdF ∘F G) ⇒ (G' ∘F IdF)
  := MakeNat {|nt X := β X|} {|nat_naturality := _|}.
Next Obligation. exact (nat_naturality β f). Qed.

(** Reuse the original comma square action. *)

(** 复用原逗号方形作用。 *)

Definition CommaRightBoundaryF : Fct (F ↓C G) (F ↓C G')
  := CommaChangeF IdF IdF IdF (CommaChangeIdLeftN F) CommaRightBoundaryN.

End RightBoundary.

(** ** Inverse Boundary and Coherence

    Supply component inverses explicitly. The unit and counit keep identity
    side maps and compare structure arrows by the supplied inverse laws. *)

(** ** 逆边界与相干性

    显式给出分量逆。单位与余单位保留恒等侧边，以给定互逆律比较结构箭头。 *)

Section InverseBoundary.
Context {A B C : Cat} (F : Fct A C) {G G' : Fct B C}.
Context (β : G ⇒ G') (Hβ : β ⦂ G ≅N G').
Let T := CommaRightBoundaryF F β.
Let R := CommaRightBoundaryF F (InvN β Hβ).

(** The unit is a square with identity side maps. *)

(** 单位是具有恒等侧边的方形。 *)

Program Definition CommaBoundaryUnitN : IdF ⇒ (R ∘F T)
  := MakeNat
    {|nt X :=
      {|CommaHom_commaSides := {|comma_left := id; comma_right := id|}
      ; CommaHom_isCommaHom := {|comma_comm := _|}
      |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  cbn. rewrite !fmap_id, !comp_id_l, !comp_id_r.
  rewrite <- comp_assoc, (fst (Hβ (comma_right_ob X)).2), comp_id_l.
  reflexivity.
Qed.
Next Obligation. split; cbn; rewrite comp_id_l, comp_id_r; reflexivity. Qed.

(** The counit uses the opposite inverse equation on the same side maps. *)

(** 余单位在同一侧边上使用另一条互逆方程。 *)

Program Definition CommaBoundaryCounitN : (T ∘F R) ⇒ IdF
  := MakeNat
    {|nt X :=
      {|CommaHom_commaSides := {|comma_left := id; comma_right := id|}
      ; CommaHom_isCommaHom := {|comma_comm := _|}
      |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  cbn. rewrite !fmap_id, !comp_id_l, !comp_id_r.
  rewrite <- comp_assoc, (snd (Hβ (comma_right_ob X)).2), comp_id_l.
  reflexivity.
Qed.
Next Obligation. split; cbn; rewrite comp_id_l, comp_id_r; reflexivity. Qed.

(** The general comma criterion supplies the saved inverse squares. *)

(** 一般逗号判据提供保存的逆方形。 *)

Definition comma_boundary_unit_iso : CommaBoundaryUnitN ⦂ IdF ≅N (R ∘F T)
  := λ X, comma_is_iso (CommaBoundaryUnitN X) iso_refl.2 iso_refl.2.

(** The counit is invertible without comparing square-law records. *)

(** 余单位可逆，而不比较方形定律记录。 *)

Definition comma_boundary_counit_iso : CommaBoundaryCounitN ⦂ (T ∘F R) ≅N IdF
  := λ X, comma_is_iso (CommaBoundaryCounitN X) iso_refl.2 iso_refl.2.

(** The forward triangle is specified equality of the two side maps. *)

(** 正向三角律是两个侧边的指定相等。 *)

Lemma comma_boundary_triangle_l (X : F ↓C G)
  : CommaBoundaryCounitN (T X) ∘ fmap T (CommaBoundaryUnitN X) ≈ id.
Proof. split; cbn; apply comp_id_l. Qed.

(** The inverse triangle has the same identity side maps. *)

(** 逆向三角律具有同样的恒等侧边。 *)

Lemma comma_boundary_triangle_r (X : F ↓C G')
  : fmap R (CommaBoundaryCounitN X) ∘ CommaBoundaryUnitN (R X) ≈ id.
Proof. split; cbn; apply comp_id_l. Qed.

End InverseBoundary.
