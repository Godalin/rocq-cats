From Cats Require Import
  Cat.Core
  Cat.Pullback
  Cat.RelationSpan
  Cat.RelationSpanPreservation.

(** * Actual Arrows Representing Relation Operations

    Reflexivity and symmetry are evaluated at universal generalized
    elements. Transitivity will use only a supplied composability pullback,
    without any globally selected products or pullbacks. *)

(** * 表示关系运算的实际箭头

    在通用广义元素处对自反性和对称性求值。
    传递性仅使用给定的可复合性拉回，不要求全局选定积或拉回。 *)

Section SpanOperations.
Context {C : Cat} {R A : C} (r s : Hom R A).

(** A supplied reflexivity operation selects a factor over the identity. *)

(** 给定的自反运算选择恒等箭头上的因子。 *)

Definition RelationSpanReflexivityMap
    (Ref : ∀ Q : C, Reflexive (@relation_span C R A r s Q)) : Hom A R
  := (Ref A id[A]).1.

(** The two reflexivity boundaries retain the original witnesses. *)

(** 两条自反边界保留原见证。 *)

Definition relation_span_reflexivity_left
    (Ref : ∀ Q : C, Reflexive (@relation_span C R A r s Q))
  : r ∘ RelationSpanReflexivityMap Ref ≈ id[A]
  := fst (Ref A id[A]).2.

(** The second boundary is stored by the same selected factor. *)

(** 第二条边界由同一选定因子保存。 *)

Definition relation_span_reflexivity_right
    (Ref : ∀ Q : C, Reflexive (@relation_span C R A r s Q))
  : s ∘ RelationSpanReflexivityMap Ref ≈ id[A]
  := snd (Ref A id[A]).2.

(** Conversely, a common section gives transparent reflexivity factors. *)

(** 反之，共同截面给出透明的自反因子。 *)

Definition relation_span_reflexivity_of_map (d : Hom A R)
    (F : r ∘ d ≈ id[A]) (G : s ∘ d ≈ id[A])
  : ∀ Q : C, Reflexive (@relation_span C R A r s Q).
Proof.
  intros Q x. exists (d ∘ x). split;
    rewrite <- comp_assoc; [rewrite F | rewrite G]; apply comp_id_l.
Defined.

(** Symmetry selects the reversal arrow at the original two legs. *)

(** 对称性在原两边处选出反转箭头。 *)

Definition RelationSpanSymmetryMap
    (Sym : ∀ Q : C, Symmetric (@relation_span C R A r s Q)) : Hom R R
  := (Sym R r s (relation_span_generic r s)).1.

(** Reversal exchanges the first leg with the second. *)

(** 反转将第一边交换为第二边。 *)

Definition relation_span_symmetry_left
    (Sym : ∀ Q : C, Symmetric (@relation_span C R A r s Q))
  : r ∘ RelationSpanSymmetryMap Sym ≈ s
  := fst (Sym R r s (relation_span_generic r s)).2.

(** The other boundary retains its original Type-valued witness. *)

(** 另一边界保留原 Type 值见证。 *)

Definition relation_span_symmetry_right
    (Sym : ∀ Q : C, Symmetric (@relation_span C R A r s Q))
  : s ∘ RelationSpanSymmetryMap Sym ≈ r
  := snd (Sym R r s (relation_span_generic r s)).2.

(** A reversal arrow acts on the same original relation factors. *)

(** 反转箭头作用于同一原关系因子。 *)

Definition relation_span_symmetry_of_map (i : Hom R R)
    (F : r ∘ i ≈ s) (G : s ∘ i ≈ r)
  : ∀ Q : C, Symmetric (@relation_span C R A r s Q).
Proof.
  intros Q x y M. exists (i ∘ M.1). split;
    rewrite <- comp_assoc; [rewrite F; exact (snd M.2)
      | rewrite G; exact (fst M.2)].
Defined.

(** ** Comparisons from Joint Monicity

    Joint monicity derives representation and involution; these are not
    additional coherence fields on the supplied relation operations. *)

(** ** 从联合单态性得到的比较

    联合单态性导出表示与对合律；它们不是给定关系运算的附加相干字段。 *)

Context (J : is_jointly_monic r s).

(** Every reflexivity factor is represented by the same chosen section. *)

(** 每个自反因子均由同一选定截面表示。 *)

Theorem relation_span_reflexivity_represents
    (Ref : ∀ Q : C, Reflexive (@relation_span C R A r s Q))
    {Q : C} (x : Hom Q A)
  : (Ref Q x).1 ≈ RelationSpanReflexivityMap Ref ∘ x.
Proof.
  apply J; rewrite <- comp_assoc;
    [rewrite relation_span_reflexivity_left | rewrite relation_span_reflexivity_right];
    rewrite comp_id_l; [exact (fst (Ref Q x).2) | exact (snd (Ref Q x).2)].
Qed.

(** Every symmetry factor is represented by the chosen reversal. *)

(** 每个对称因子均由选定反转表示。 *)

Theorem relation_span_symmetry_represents
    (Sym : ∀ Q : C, Symmetric (@relation_span C R A r s Q))
    {Q : C} {x y : Hom Q A} (M : relation_span r s x y)
  : (Sym Q x y M).1 ≈ RelationSpanSymmetryMap Sym ∘ M.1.
Proof.
  apply J; rewrite <- comp_assoc;
    [rewrite relation_span_symmetry_left, (snd M.2)
      | rewrite relation_span_symmetry_right, (fst M.2)];
    [exact (fst (Sym Q x y M).2) | exact (snd (Sym Q x y M).2)].
Qed.

(** Reversal is an involution in specified Hom equality, not native equality. *)

(** 反转在指定 Hom 相等下是对合，而非原生相等。 *)

Theorem relation_span_symmetry_involution
    (Sym : ∀ Q : C, Symmetric (@relation_span C R A r s Q))
  : RelationSpanSymmetryMap Sym ∘ RelationSpanSymmetryMap Sym ≈ id[R].
Proof.
  apply J; rewrite <- comp_assoc, comp_id_r;
    [rewrite relation_span_symmetry_left, relation_span_symmetry_right
      | rewrite relation_span_symmetry_right, relation_span_symmetry_left]; reflexivity.
Qed.

End SpanOperations.

(** ** Transitivity on a Given Composability Pullback

    Fix the actual pullback vertex and legs. Generic composition reads the
    supplied transitivity operation; reconstruction uses this same pullback
    mediator and never selects another vertex. *)

(** ** 给定可复合性拉回上的传递性

    固定实际拉回顶点及两边。通用复合读取给定的传递运算；
    重构使用同一拉回中介，不另选顶点。 *)

Section SpanTransitivity.
Context {C : Cat} {R A P : C} (r s : Hom R A) (l m : Hom P R)
  (H : is_pullback s r P l m).

(** The first composable generic relation uses precisely the first leg. *)

(** 第一个可复合通用关系恰好使用第一条边。 *)

Definition relation_span_composable_left
  : relation_span r s (r ∘ l) (s ∘ l).
Proof. exists l. split; reflexivity. Defined.

(** The second uses the other leg and the given square boundary. *)

(** 第二个使用另一条边及给定方形边界。 *)

Definition relation_span_composable_right
  : relation_span r s (s ∘ l) (s ∘ m).
Proof. exists m. split; [symmetry; exact (fst H) | reflexivity]. Defined.

(** Read the exact factor stored by generic transitivity. *)

(** 读取通用传递性保存的确切因子。 *)

Definition RelationSpanTransitivityMap
    (Tr : ∀ Q : C, Transitive (@relation_span C R A r s Q)) : Hom P R
  := (Tr P (r ∘ l) (s ∘ l) (s ∘ m)
       relation_span_composable_left relation_span_composable_right).1.

(** The composite retains the first source boundary. *)

(** 复合保留第一个源边界。 *)

Definition relation_span_transitivity_left
    (Tr : ∀ Q : C, Transitive (@relation_span C R A r s Q))
  : r ∘ RelationSpanTransitivityMap Tr ≈ r ∘ l
  := fst (Tr P (r ∘ l) (s ∘ l) (s ∘ m)
       relation_span_composable_left relation_span_composable_right).2.

(** The other boundary retains the last target. *)

(** 另一边界保留最后的目标。 *)

Definition relation_span_transitivity_right
    (Tr : ∀ Q : C, Transitive (@relation_span C R A r s Q))
  : s ∘ RelationSpanTransitivityMap Tr ≈ s ∘ m
  := snd (Tr P (r ∘ l) (s ∘ l) (s ∘ m)
       relation_span_composable_left relation_span_composable_right).2.

(** Compose actual factors using only the supplied pullback mediator. *)

(** 仅使用给定拉回中介复合实际因子。 *)

Definition relation_span_transitivity_of_map (t : Hom P R)
    (F : r ∘ t ≈ r ∘ l) (G : s ∘ t ≈ s ∘ m)
  : ∀ Q : C, Transitive (@relation_span C R A r s Q).
Proof.
  intros Q x y z M N.
  assert (K : s ∘ M.1 ≈ r ∘ N.1).
  { transitivity y; [exact (snd M.2) | symmetry; exact (fst N.2)]. }
  pose (D := snd H Q M.1 N.1 K).
  exists (t ∘ D.1). split.
  - rewrite <- comp_assoc, F, comp_assoc, (fst (this D.2)).
    exact (fst M.2).
  - rewrite <- comp_assoc, G, comp_assoc, (snd (this D.2)).
    exact (snd N.2).
Defined.

End SpanTransitivity.
