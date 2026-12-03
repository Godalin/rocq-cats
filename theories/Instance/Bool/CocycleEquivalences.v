From Cats Require Export
  Instance.Bool.CocycleAllMaps
  Instance.Set.Simplicial.Cocycle.Equivalence.

Local Open Scope algebra_scope.

(** * The Invertible Class of Boolean Cocycle Self-Maps

    The full classifier sends composition to conjunction and identity to
    true. A natural inverse therefore exists exactly in the true class.
    The construction retains an actual identity inverse and cylinders. *)

(** * Boolean Cocycle 自映射的可逆类

    完整分类器将复合送到合取、恒等送到 true。因此自然逆恰好在 true 类中
    存在，构造保留实际恒等逆及柱。 *)

(** A chosen inverse forces the true classifier value. *)

(** 选定逆强制分类值为 true。 *)

Lemma bool_cocycle_iso_value (a : BoolCocycleModel ⇒ BoolCocycleModel)
    (H : @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ a)
  : bool_cocycle_all_map_value_resp a = true.
Proof.
  pose proof (@func_proper _ _ bool_cocycle_all_map_value_resp _ _
    (cocycle_homotopy_map_eq (M := BoolS_Monoid) (fst H.2))) as E.
  change (bool_cocycle_all_map_value_resp
    ((H.1 : CocycleHomotopyMonoid BoolS_Monoid) ⋅
      (a : CocycleHomotopyMonoid BoolS_Monoid)) = true) in E.
  rewrite bool_cocycle_all_map_mul_value in E.
  destruct (bool_cocycle_all_map_value_resp H.1),
    (bool_cocycle_all_map_value_resp a); try discriminate; reflexivity.
Qed.

(** A true value chooses the actual identity as inverse. Natural equality
    to identity, rather than native record equality, supplies the laws. *)

(** true 值选取实际恒等为逆；自然等于恒等而非原生记录相等提供逆律。 *)

Definition bool_cocycle_iso_of_true (a : BoolCocycleModel ⇒ BoolCocycleModel)
    (E : bool_cocycle_all_map_value_resp a = true)
  : @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ a.
Proof.
  assert (N : a ≈N IdN).
  { apply (fst (cocycle_all_map_homotopy_iff a IdN)).
    transitivity (bool_cocycle_all_map_repr_resp (bool_cocycle_all_map_value_resp a)).
    - symmetry. apply bool_cocycle_all_map_η.
    - exact (@func_proper _ _ bool_cocycle_all_map_repr_resp _ _ E). }
  exists (IdN : BoolCocycleModel ⇒ BoolCocycleModel). split.
  - change ((IdN ∘Nv a) ≈N IdN).
    transitivity a; [intros n; apply comp_id_l | exact N].
  - change ((a ∘Nv IdN) ≈N IdN).
    transitivity a; [intros n; apply comp_id_r | exact N].
Defined.

(** Keep the same chosen inverse and both constructed actual cylinders. *)

(** 保留同一个选定逆及两份构造的实际柱。 *)

Definition bool_cocycle_homotopy_equiv_of_true
    (a : BoolCocycleModel ⇒ BoolCocycleModel)
    (E : bool_cocycle_all_map_value_resp a = true)
  : is_cocycle_homotopy_equiv a
  := cocycle_is_iso_homotopy_equiv a (bool_cocycle_iso_of_true a E).

(** The complete natural-invertibility criterion. *)

(** 完整的自然可逆性判据。 *)

Lemma bool_cocycle_is_iso_iff (a : BoolCocycleModel ⇒ BoolCocycleModel)
  : @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ a ↔
      bool_cocycle_all_map_value_resp a = true.
Proof. split; [apply bool_cocycle_iso_value | apply bool_cocycle_iso_of_true]. Qed.

(** The same criterion for actual two-sided homotopy equivalences. *)

(** 实际双侧同伦等价具有相同判据。 *)

Lemma bool_cocycle_homotopy_equiv_iff (a : BoolCocycleModel ⇒ BoolCocycleModel)
  : is_cocycle_homotopy_equiv a ↔ bool_cocycle_all_map_value_resp a = true.
Proof.
  split.
  - intro H. exact (bool_cocycle_iso_value a (cocycle_homotopy_equiv_is_iso a H)).
  - apply bool_cocycle_homotopy_equiv_of_true.
Qed.

(** Collapse has no natural inverse. *)

(** 塌缩没有自然逆。 *)

Lemma bool_cocycle_collapse_not_iso
  : ¬ @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ BoolCocycleCollapseN.
Proof. intro H. pose proof (bool_cocycle_iso_value _ H) as E. discriminate E. Qed.

(** Collapse also has no actual two-sided homotopy inverse. *)

(** 塌缩也没有实际双侧同伦逆。 *)

Lemma bool_cocycle_collapse_not_homotopy_equiv
  : ¬ is_cocycle_homotopy_equiv BoolCocycleCollapseN.
Proof.
  intro H. exact (bool_cocycle_collapse_not_iso
    (cocycle_homotopy_equiv_is_iso _ H)).
Qed.
