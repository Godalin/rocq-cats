From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Coequalizer.

(** * Regular Epimorphisms

    Retain a parallel pair and its coequalizer property in [Type]. No chosen
    coequalizers or kernel pairs are required. *)

(** * 正规满态射

    在 [Type] 中保留平行箭头对及其余等化性质，不要求选定余等化子或核对。 *)

Definition is_regular_epi {C : Cat} {A B : C} (e : Hom A B) : Type
  := ∃ X : C, ∃ r s : Hom X A, is_coequalizer r s B e.

(** A regular epimorphism is epimorphic by opposite equalizer cancellation. *)

(** 正规满态射由反范畴中的等化子消去律成为满态射。 *)

Theorem regular_epi_epi {C : Cat} {A B : C} {e : Hom A B}
    (E : is_regular_epi e) : is_epi e.
Proof.
  destruct E as [X [r [s H]]].
  intros Z u v F. exact (coequalizer_hom_ext H u v F).
Qed.

(** ** Diagonals against Monomorphisms

    The original coequalizer mediator lifts a commuting square. Monicity
    derives the required coequalizing equation, rather than adding data. *)

(** ** 关于单态射的对角

    原余等化中介提升交换方形。单态性导出所需余等化方程，不增加数据。 *)

Section RegularEpiDiagonal.
Context {C : Cat} {A B X Y : C} (e : Hom A B)
  (E : is_regular_epi e) (m : X ↣ Y)
  (a : Hom A X) (b : Hom B Y) (H : m ∘ a ≈ b ∘ e).

(** Retain the mediator of the pair stored by [E]. *)

(** 保留 [E] 所存平行对的中介。 *)

Definition regular_epi_diagonal : Hom B X.
Proof.
  destruct E as [K [r [s F]]].
  assert (L : a ∘ r ≈ a ∘ s).
  { apply (@mor_mono C X Y m K).
    rewrite <- !comp_assoc, H, !comp_assoc, (fst F). reflexivity. }
  exact ((snd F X a L).1 : Hom B X).
Defined.

(** The top triangle is the original mediator equation. *)

(** 上三角形就是原中介方程。 *)

Theorem regular_epi_diagonal_top : regular_epi_diagonal ∘ e ≈ a.
Proof.
  unfold regular_epi_diagonal. destruct E as [K [r [s F]]].
  exact (this (snd F X a _).2).
Qed.

(** Epimorphic cancellation gives the bottom triangle. *)

(** 满态消去给出下三角形。 *)

Theorem regular_epi_diagonal_bottom : m ∘ regular_epi_diagonal ≈ b.
Proof.
  apply (regular_epi_epi E).
  rewrite comp_assoc, regular_epi_diagonal_top. exact H.
Qed.

(** The top triangle determines the diagonal in specified Hom equality. *)

(** 上三角形在指定 Hom 相等下确定对角。 *)

Theorem regular_epi_diagonal_unique (d : Hom B X) (D : d ∘ e ≈ a)
  : d ≈ regular_epi_diagonal.
Proof. apply (regular_epi_epi E). rewrite D, regular_epi_diagonal_top. reflexivity. Qed.

End RegularEpiDiagonal.

(** Independent presentations of regularity and independent square laws give
    equal diagonals whenever the top arrows agree. *)

(** 当上边箭头相等时，独立正规性展示与独立方形律给出相等对角。 *)

Theorem regular_epi_diagonal_congr {C : Cat} {A B X Y : C}
    (e : Hom A B) (E : is_regular_epi e) (m : X ↣ Y)
    (a : Hom A X) (b : Hom B Y) (H : m ∘ a ≈ b ∘ e)
    (E' : is_regular_epi e)
    (a' : Hom A X) (b' : Hom B Y) (H' : m ∘ a' ≈ b' ∘ e)
    (F : a ≈ a')
  : regular_epi_diagonal e E m a b H ≈ regular_epi_diagonal e E' m a' b' H'.
Proof.
  apply (regular_epi_epi E).
  rewrite !regular_epi_diagonal_top. exact F.
Qed.

(** A regular epimorphic monomorphism has the same diagonal as its inverse;
    no balancedness assumption or new inverse choice is needed. *)

(** 正规满单态射以同一对角为逆，无需平衡性假设或新的逆选择。 *)

Definition regular_epi_mono_iso {C : Cat} {A B : C}
    (m : A ↣ B) (E : is_regular_epi m) : is_iso m.
Proof.
  assert (H : m ∘ id[A] ≈ id[B] ∘ m).
  { rewrite comp_id_l, comp_id_r. reflexivity. }
  exists (regular_epi_diagonal m E m id[A] id[B] H). split.
  - exact (regular_epi_diagonal_top m E m id[A] id[B] H).
  - exact (regular_epi_diagonal_bottom m E m id[A] id[B] H).
Defined.
