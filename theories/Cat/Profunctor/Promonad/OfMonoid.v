From Cats Require Export
  Cat.Profunctor.Promonad.Monoid.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism
  Cat.Profunctor.Associator
  Cat.Profunctor.Compose.
From Cats.Set.Category Require Import
  Core
  Product.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Operations of a Strong Profunctor Monoid

    Evaluate the supplied unit on represented pure arrows and its supplied
    multiplication on original coend generators. Stored monoid diagrams
    derive operational laws; no operation or preservation witness is chosen
    independently of that monoid presentation. *)

(** * 强 Profunctor 幺半群的运算

    在所表示纯箭头上求值给定单位，在原 coend 生成元上求值给定乘法。
    所存幺半群图导出运算律，不独立于该呈现另选运算或保持性见证。 *)

Section Converse.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).
Context (P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC).
Let K := @StrongProfCat _ MC.
Let SM := StrongProfMonoidal MC HC.
#[local] Existing Instance SM.
Let t Q P := @StrongProfComp C MC Q P (HC Q P).
Context (M : @HasMonoidObj K SM P).
Let eK := @monoid_obj_unit K SM P M.
Let mK := @monoid_obj_mul K SM P M.
Let e := eK.1.
Let m := mK.1.
(** These local views read only the supplied family at the five used pairs. *)

(** 这些局部视图只读取给定族在所用五对对象处的选择。 *)

#[local] Instance monoid_self_comp : HasProfComp C C C P P := HC P P.
#[local] Instance monoid_hom_l : HasProfComp C C C (HomProf C) P
  := HC (StrongHomProf MC) P.
#[local] Instance monoid_hom_r : HasProfComp C C C P (HomProf C)
  := HC P (StrongHomProf MC).
#[local] Instance monoid_triple_l : HasProfComp C C C P (t P P) := HC P (t P P).
#[local] Instance monoid_triple_r : HasProfComp C C C (t P P) P := HC (t P P) P.

(** The original unit component supplies pure lifting. *)

(** 原单位分量提供纯提升。 *)

Definition monoid_promonad_pure {X Y : C} (f : Hom X Y) : P (X,Y)
  := e (X,Y) (Lift f).

(** The original multiplication follows the chosen generator insertion. *)

(** 原乘法接在选定生成元插入之后。 *)

Definition monoid_promonad_seq_resp {X Y Z : C} : (P (X,Y) ×S P (Y,Z)) →r P (X,Z)
  := m (X,Z) ∘r @prof_comp_inject C C C P P X Z
      (@hasProfCompCoend C C C P P (HC P P) X Z) Y.

(** The stored left unit diagram is transported through the existing
    tensor/input-map comparison. Equality compares underlying arrows. *)

(** 所存左单位图经已有张量／输入映射比较运输，相等只比较底层箭头。 *)

Lemma monoid_promonad_unit_l_path
  : (@CompN _ _ _ _ _ m
      (@ProfCompMapN C C C (StrongHomProf MC) P P P
        (HC (StrongHomProf MC) P) (HC P P) e IdN)) ≈N
      @ProfLeftUnitorN C C P (HC (StrongHomProf MC) P).
Proof.
  change (@HomEq K _ _
    (@comp K _ _ _ mK
      (@StrongProfCompMap C MC (StrongHomProf MC) P P P
        (HC (StrongHomProf MC) P) (HC P P) eK (@id K P)))
    (tensor_unitor_l (C := K) P).1).
  transitivity (@comp K _ _ _ mK
    (tensor_map (IM := HasMonoidal_interchange SM) eK (@id K P))).
  - symmetry. apply (@comp_proper K); [reflexivity|].
    exact (@strong_prof_monoidal_map C MC HC (StrongHomProf MC) P P P eK (@id K P)).
  - exact (monoid_obj_unit_l (@isMonoidObj K SM P M)).
Qed.

(** The stored right diagram retains the opposite-derived original unitor. *)

(** 所存右单位图保留由反范畴导出的原单位子。 *)

Lemma monoid_promonad_unit_r_path
  : (@CompN _ _ _ _ _ m
      (@ProfCompMapN C C C P P (StrongHomProf MC) P
        (HC P (StrongHomProf MC)) (HC P P) IdN e)) ≈N
      @ProfRightUnitorN C C P (HC P (StrongHomProf MC)).
Proof.
  change (@HomEq K _ _
    (@comp K _ _ _ mK
      (@StrongProfCompMap C MC P P (StrongHomProf MC) P
        (HC P (StrongHomProf MC)) (HC P P) (@id K P) eK))
    (tensor_unitor_r (C := K) P).1).
  transitivity (@comp K _ _ _ mK
    (tensor_map (IM := HasMonoidal_interchange SM) (@id K P) eK)).
  - symmetry. apply (@comp_proper K); [reflexivity|].
    exact (@strong_prof_monoidal_map C MC HC P P (StrongHomProf MC) P (@id K P) eK).
  - exact (monoid_obj_unit_r (@isMonoidObj K SM P M)).
Qed.

(** Move the specified reassociation inverse across the stored monoid
    associativity diagram; the resulting path is in execution order. *)

(** 将指定重结合逆移过所存幺半群结合图，得到执行次序方向的路径。 *)

Lemma monoid_promonad_assoc_path
  : (m ∘Nv @ProfCompMapN C C C P P (t P P) P
        (HC P (t P P)) (HC P P) IdN m) ≈N
      (m ∘Nv @ProfCompMapN C C C (t P P) P P P
        (HC (t P P) P) (HC P P) m IdN ∘Nv
        @ProfAssociatorN C C C C P P P
          (HC P P) (HC P P) (HC P (t P P)) (HC (t P P) P)).
Proof.
  pose (b := @StrongProfCompMap C MC (t P P) P P P
    (HC (t P P) P) (HC P P) mK (@id K P)).
  pose (l := @StrongProfCompMap C MC P P (t P P) P
    (HC P (t P P)) (HC P P) (@id K P) mK).
  pose (i := @StrongProfAssociator C MC P P P
    (HC P P) (HC P P) (HC P (t P P)) (HC (t P P) P)).
  change (@HomEq K _ _ (@comp K _ _ _ mK l)
    (@comp K _ _ _ (@comp K _ _ _ mK b) i.1)).
  symmetry. apply (snd (@iso_move_r K _ _ _ i _ _)).
  transitivity (@comp K _ _ _ mK
    (tensor_map (IM := HasMonoidal_interchange SM) mK (@id K P))).
  - symmetry. apply (@comp_proper K); [reflexivity|].
    exact (@strong_prof_monoidal_map C MC HC (t P P) P P P mK (@id K P)).
  - transitivity (@comp K _ _ _
      (@comp K _ _ _ mK
        (tensor_map (IM := HasMonoidal_interchange SM) (@id K P) mK))
      (tensor_assoc (C := K) P P P).1).
    + exact (monoid_obj_assoc (@isMonoidObj K SM P M)).
    + apply (@comp_proper K); [|reflexivity].
      apply (@comp_proper K); [reflexivity|].
      exact (@strong_prof_monoidal_map C MC HC P P (t P P) P (@id K P) mK).
Qed.

(** Unit and associativity diagrams evaluate on their original generators
    to provide all operational laws. Pure Proper is still derived from units. *)

(** 单位与结合图在原生成元上的求值提供全部运算律，纯提升保相等性仍由单位律导出。 *)

Program Definition MonoidHasPromonadOps : HasPromonadOps P
  :=
  {|promonad_pure X Y f := monoid_promonad_pure f
  ; promonad_seq_resp X Y Z := monoid_promonad_seq_resp
  ; isPromonadOps :=
      {|promonad_unit_l X Y Z f y := _
      ; promonad_unit_r X Y Z x g := _
      ; promonad_assoc W X Y Z x y z := _
      |}
  |}.
Next Obligation.
  pose proof (monoid_promonad_unit_r_path (X,Z)
    (@prof_comp_inject C C C P (StrongHomProf MC) X Z
      (@hasProfCompCoend C C C P (StrongHomProf MC) (HC P (StrongHomProf MC)) X Z)
      Y (Lift f,y))) as E.
  change (m (X,Z) (@ProfCompMapN C C C P P (StrongHomProf MC) P
    (HC P (StrongHomProf MC)) (HC P P) IdN e (X,Z)
    (ιPr[P; HomProf C; Y] (Lift f,y))) ≈S
    prof_right_unit_out P X Z (ιPr[P; HomProf C; Y] (Lift f,y))) in E.
  rewrite (@prof_comp_map_inject C C C P P (StrongHomProf MC) P
    (HC P (StrongHomProf MC)) (HC P P) IdN e X Y Z (Lift f) y) in E.
  rewrite (@prof_right_unit_β C C P X Z
    (@hasProfCompCoend C C C P (StrongHomProf MC) (HC P (StrongHomProf MC)) X Z)
    Y f y) in E.
  exact E.
Qed.
Next Obligation.
  pose proof (monoid_promonad_unit_l_path (X,Z)
    (@prof_comp_inject C C C (StrongHomProf MC) P X Z
      (@hasProfCompCoend C C C (StrongHomProf MC) P (HC (StrongHomProf MC) P) X Z)
      Y (x,Lift g))) as E.
  change (m (X,Z) (@ProfCompMapN C C C (StrongHomProf MC) P P P
    (HC (StrongHomProf MC) P) (HC P P) e IdN (X,Z)
    (ιPr[HomProf C; P; Y] (x,Lift g))) ≈S
    prof_left_unit_out P X Z (ιPr[HomProf C; P; Y] (x,Lift g))) in E.
  rewrite (@prof_comp_map_inject C C C (StrongHomProf MC) P P P
    (HC (StrongHomProf MC) P) (HC P P) e IdN X Y Z x (Lift g)) in E.
  rewrite (@prof_left_unit_β C C P X Z
    (@hasProfCompCoend C C C (StrongHomProf MC) P (HC (StrongHomProf MC) P) X Z)
    Y x g) in E.
  exact E.
Qed.
Next Obligation.
  pose proof (monoid_promonad_assoc_path (W,Z)
    (@prof_comp_inject C C C P (t P P) W Z
      (@hasProfCompCoend C C C P (t P P) (HC P (t P P)) W Z) Y
      (@prof_comp_inject C C C P P W Y
        (@hasProfCompCoend C C C P P (HC P P) W Y) X (x,y),z))) as E.
  change (m (W,Z) (@ProfCompMapN C C C P P (t P P) P
    (HC P (t P P)) (HC P P) IdN m (W,Z)
    (ιPr[P; t P P; Y] (ιPr[P; P; X] (x,y),z))) ≈S
    m (W,Z) (@ProfCompMapN C C C (t P P) P P P
      (HC (t P P) P) (HC P P) m IdN (W,Z)
      (@prof_associator C C C C P P P (HC P P) (HC P P) W Z
        (@hasProfCompCoend C C C P (t P P) (HC P (t P P)) W Z)
        (@hasProfCompCoend C C C (t P P) P (HC (t P P) P) W Z)
        (ιPr[P; t P P; Y] (ιPr[P; P; X] (x,y),z))))) in E.
  pose (v := ιPr[P; t P P; Y] (ιPr[P; P; X] (x,y),z)).
  pose (w := ιPr[t P P; P; X] (x,ιPr[P; P; Y] (y,z))).
  pose (L := @ProfCompMapN C C C P P (t P P) P
    (HC P (t P P)) (HC P P) IdN m (W,Z)).
  pose (R := @ProfCompMapN C C C (t P P) P P P
    (HC (t P P) P) (HC P P) m IdN (W,Z)).
  pose (a := @prof_associator C C C C P P P (HC P P) (HC P P) W Z
    (@hasProfCompCoend C C C P (t P P) (HC P (t P P)) W Z)
    (@hasProfCompCoend C C C (t P P) P (HC (t P P) P) W Z)).
  transitivity (m (W,Z) (L v)).
  - symmetry. apply func_proper.
    exact (@prof_comp_map_inject C C C P P (t P P) P
      (HC P (t P P)) (HC P P) IdN m W Y Z (ιPr[P; P; X] (x,y)) z).
  - transitivity (m (W,Z) (R (a v))); [exact E|].
    transitivity (m (W,Z) (R w)).
    + apply func_proper. apply func_proper.
      exact (@prof_associator_β C C C C P P P (HC P P) (HC P P) W Z
        (@hasProfCompCoend C C C P (t P P) (HC P (t P P)) W Z)
        (@hasProfCompCoend C C C (t P P) P (HC (t P P) P) W Z) X Y x y z).
    + apply func_proper.
      exact (@prof_comp_map_inject C C C (t P P) P P P
        (HC (t P P) P) (HC P P) m IdN W X Z x (ιPr[P; P; Y] (y,z))).
Qed.

(** The stored unit and multiplication strength squares give compatibility
    of exactly these extracted operations. *)

(** 所存单位及乘法强度方块给出这些相同提取运算的相容性。 *)

Program Definition MonoidPromonadIsStrength
  : IsPromonadStrength MC MonoidHasPromonadOps
    (StrongProf_hasProfStrength P)
  :=
  {|promonad_strength_pure X Y Z f := _
  ; promonad_strength_seq X Y W Z x y := _
  |}.
Next Obligation.
  symmetry. exact (eK.2 Z X Y (Lift f)).
Qed.
Next Obligation.
  change ((prof_strength (S := StrongProf_hasProfStrength P) Z)
    (m (X,W) (ιPr[P; P; Y] (x,y))) ≈S
    m (Z ⊗ X,Z ⊗ W) (ιPr[P; P; Z ⊗ Y]
      ((prof_strength (S := StrongProf_hasProfStrength P) Z) x,
       (prof_strength (S := StrongProf_hasProfStrength P) Z) y))).
  transitivity (m (Z ⊗ X,Z ⊗ W)
    (prof_comp_strength MC P P
      (SQ := StrongProf_hasProfStrength P)
      (SP := StrongProf_hasProfStrength P)
      Z X W (ιPr[P; P; Y] (x,y)))).
  - symmetry. exact (mK.2 Z X W (ιPr[P; P; Y] (x,y))).
  - apply func_proper.
    exact (@prof_comp_strength_inject C MC P P
      (StrongProf_hasProfStrength P) (StrongProf_hasProfStrength P)
      Z X W
      (@hasProfCompCoend C C C P P (HC P P) (Z ⊗ X) (Z ⊗ W))
      (@hasProfCompCoend C C C P P (HC P P) X W) Y x y).
Qed.

(** Bundle exactly the native profunctor and the extracted operations. *)

(** 恰好打包原生 profunctor 与提取运算。 *)

Definition MonoidPromonadOps : PromonadOps C
  := MakePromonadOps P MonoidHasPromonadOps.

(** Reassembly recovers the supplied unit as a natural map, without
    identifying its strength-preservation witness. *)

(** 重新装配按自然映射相等恢复给定单位，不识别其强度保持性见证。 *)

Lemma monoid_promonad_reassemble_unit
  : @HomEq K _ _
      (@StrongPromonadUnit C MC P MonoidHasPromonadOps MonoidPromonadIsStrength) eK.
Proof. intros [X Y] [f]. reflexivity. Qed.

(** Generator extensionality recovers the supplied multiplication on the
    entire original selected coend, rather than comparing law records. *)

(** 生成元外延性在整个原选定 coend 上恢复给定乘法，而不比较定律记录。 *)

Lemma monoid_promonad_reassemble_mul
  : @HomEq K _ _
      (@StrongPromonadMul C MC HC P MonoidHasPromonadOps MonoidPromonadIsStrength) mK.
Proof.
  intros [X Z].
  change ((@promonad_coend_mul C P MonoidHasPromonadOps X Z
    (@hasProfCompCoend C C C P P (HC P P) X Z)) ≈f m (X,Z)).
  apply (@prof_comp_hom_ext C C C P P X Z
    (@hasProfCompCoend C C C P P (HC P P) X Z) (P (X,Z))).
  intros Y [x y].
  transitivity (x ⋙ᵖ[MonoidHasPromonadOps] y).
  - exact (@promonad_coend_mul_β C P MonoidHasPromonadOps X Z
      (@hasProfCompCoend C C C P P (HC P P) X Z) Y x y).
  - reflexivity.
Qed.

End Converse.

(** ** Returning the Original Operations

    Start with supplied compatible operations and form their accepted
    conditional monoid. Extraction keeps pure lifting computationally and
    sequencing by the original selected mediator's generator equation. *)

(** ** 返回原运算

    从给定相容运算构造已验收的条件幺半群。提取在计算上保留纯提升，并由原选定
    中介的生成元方程保持顺序运算。 *)

Section OperationalReturn.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).
Context (P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC).
Context (H : HasPromonadOps P)
  (HS : IsPromonadStrength MC H (StrongProf_hasProfStrength P)).
Let M := StrongPromonadHasMonoidObj MC HC P H HS.
Let R := MonoidHasPromonadOps MC HC P M.

(** Pure lifting returns the same selected value. *)

(** 纯提升返回相同选定值。 *)

Lemma promonad_monoid_return_pure {X Y : C} (f : Hom X Y)
  : pureᵖ[R; f] ≈S pureᵖ[H; f].
Proof. reflexivity. Qed.

(** Sequencing returns by designated equality for the original coend choice. *)

(** 顺序运算通过原 coend 选择的指定相等返回。 *)

Lemma promonad_monoid_return_seq {X Y Z : C} (x : P (X,Y)) (y : P (Y,Z))
  : x ⋙ᵖ[R] y ≈S x ⋙ᵖ[H] y.
Proof.
  exact (@promonad_coend_mul_β C P H X Z
    (@hasProfCompCoend C C C P P (HC P P) X Z) Y x y).
Qed.

End OperationalReturn.
