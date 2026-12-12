From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Subobject
  Topos.Sub
  Topos.ImageStability
  Topos.EpiDescent
  Topos.EffectiveEquivalence
  Topos.QuotientMap.

(** * Detecting Monicity along Epimorphic Covers

    Fix named elementary-topos choices. Two pullbacks of the supplied epi
    give a common cover on which generalized elements lift. Stable epis
    then descend the cancellation equation; no sections are chosen. *)

(** * 沿满覆盖检测单态性

    固定具名初等拓扑斯选择。给定满态射的两次拉回给出广义元素可提升的共同
    覆盖，再由满态稳定性下降消去方程，不选择截面。 *)

Section CoveredMonicity.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** Kernel reflection after an epi cover detects monicity before the cover. *)

(** 满覆盖后的核反映性质可检测覆盖前的单态性。 *)

Theorem topos_epi_cover_mono {A B Z : C} (e : Hom A B) (E : is_epi e)
    (m : Hom B Z)
    (H : ∀ Q (a b : Hom Q A),
      m ∘ (e ∘ a) ≈ m ∘ (e ∘ b) → e ∘ a ≈ e ∘ b)
  : is_mono m.
Proof.
  intros Q x y F.
  pose (p1 := pb2 e x).
  pose (a1 := pb1 e x).
  pose (p2 := pb2 e (y ∘ p1)).
  pose (a2 := pb1 e (y ∘ p1)).
  assert (C1 : e ∘ (a1 ∘ p2) ≈ (x ∘ p1) ∘ p2).
  { unfold a1, p1. rewrite <- comp_assoc, pullback_comm. reflexivity. }
  assert (C2 : e ∘ a2 ≈ (y ∘ p1) ∘ p2).
  { exact (pullback_comm (f := e) (g := y ∘ p1)). }
  apply (topos_pullback_epi (pullback_universal (f := e) (g := x)) E).
  apply (topos_pullback_epi (pullback_universal (f := e) (g := y ∘ p1)) E).
  transitivity (e ∘ (a1 ∘ p2)); [symmetry; exact C1 |].
  transitivity (e ∘ a2); [apply H | exact C2].
  rewrite C1, C2, <- !comp_assoc, F. reflexivity.
Qed.

End CoveredMonicity.

(** * Epi and Mono Criteria for Quotient Maps

    Use the existing quotients and supplied relation factor. Target-image
    coverage detects epis, while reflection of actual relation factors
    detects monos. Both criteria use specified equality, not representatives. *)

(** * 商映射的满态与单态判据

    使用已有商及给定关系因子。目标像覆盖检测满态性，实际关系因子的反映性
    检测单态性；两种判据均使用指定相等，而非代表元。 *)

Section QuotientMorphisms.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B : C} (R : Sub (A × A)) (S : Sub (B × B))
  (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩))
  (ES : ∀ Q : C, Equivalence (λ x y : Hom Q B, is_factored_through S ⟨x, y⟩))
  (f : Hom A B) (F : is_factored_through S ((f × f) ∘ R)).

(** Coverage by the composite with the target projection suffices for an epi. *)

(** 与目标投影复合后的覆盖性足以推出满态。 *)

Theorem quotient_map_epi (E : is_epi (equivalence_quotient S ∘ f))
  : is_epi (QuotientMap R S ER ES f F).
Proof.
  intros Z a b H. apply E.
  rewrite <- (quotient_map_beta R S ER ES f F), <- !comp_assoc, H. reflexivity.
Qed.

(** Conversely an epimorphic quotient map covers the target quotient. *)

(** 反之，满态的商映射覆盖目标商。 *)

Theorem quotient_map_epi_coverage (E : is_epi (QuotientMap R S ER ES f F))
  : is_epi (equivalence_quotient S ∘ f).
Proof.
  intros Z a b H. apply E. apply (equivalence_quotient_epi R).
  rewrite !comp_assoc, (quotient_map_beta R S ER ES f F). exact H.
Qed.

(** A base epimorphism automatically supplies the coverage condition. *)

(** 基底满态射自动给出覆盖条件。 *)

Theorem quotient_map_of_epi (E : is_epi f)
  : is_epi (QuotientMap R S ER ES f F).
Proof.
  apply quotient_map_epi. intros Z a b H.
  apply (equivalence_quotient_epi S). apply E.
  rewrite !comp_assoc. exact H.
Qed.

(** Monicity reflects target relation membership to an actual source factor. *)

(** 单态性将目标关系成员反映为实际的源关系因子。 *)

Definition quotient_map_reflect (M : is_mono (QuotientMap R S ER ES f F))
    {Q : C} (x y : Hom Q A)
    (H : is_factored_through S ⟨f ∘ x, f ∘ y⟩)
  : is_factored_through R ⟨x, y⟩.
Proof.
  apply (snd (equivalence_quotient_relation R ER x y)). apply M.
  rewrite <- !comp_assoc, (quotient_map_beta R S ER ES f F), !comp_assoc.
  exact (fst (equivalence_quotient_relation S ES (f ∘ x) (f ∘ y)) H).
Defined.

(** Relation reflection is sufficient for monicity; no monicity of f is
    required. Generalized quotient elements are tested under epi covers. *)

(** 关系反映性足以推出单态性，无需 f 为单态射；在满覆盖下测试广义商元素。 *)

Theorem quotient_map_mono
    (V : ∀ Q (x y : Hom Q A),
      is_factored_through S ⟨f ∘ x, f ∘ y⟩ → is_factored_through R ⟨x, y⟩)
  : is_mono (QuotientMap R S ER ES f F).
Proof.
  apply (topos_epi_cover_mono (equivalence_quotient R) (equivalence_quotient_epi R)).
  intros Q x y H.
  apply (fst (equivalence_quotient_relation R ER x y)). apply V.
  apply (snd (equivalence_quotient_relation S ES (f ∘ x) (f ∘ y))).
  rewrite <- !comp_assoc, <- (quotient_map_beta R S ER ES f F), !comp_assoc.
  exact H.
Qed.

(** Package the same quotient arrow with the derived monicity law. *)

(** 以导出的单态律打包同一个商箭头。 *)

Program Definition QuotientMapMono
    (V : ∀ Q (x y : Hom Q A),
      is_factored_through S ⟨f ∘ x, f ∘ y⟩ → is_factored_through R ⟨x, y⟩)
  : EquivalenceQuotient R ↣ EquivalenceQuotient S
  := MakeMono (QuotientMap R S ER ES f F) {|mor_mono := _|}.
Next Obligation. exact (quotient_map_mono V). Qed.

(** Coverage and reflection give a specified quotient inverse by the
    existing classifier-based balancedness theorem, without a base inverse. *)

(** 覆盖性及反映性通过已有分类子平衡性定理给出指定商逆，无需基底逆。 *)

Definition QuotientMapCoveredIso
    (E : is_epi (equivalence_quotient S ∘ f))
    (V : ∀ Q (x y : Hom Q A),
      is_factored_through S ⟨f ∘ x, f ∘ y⟩ → is_factored_through R ⟨x, y⟩)
  : is_iso (QuotientMap R S ER ES f F)
  := topos_mono_epi_iso (QuotientMapMono V) (quotient_map_epi E).

End QuotientMorphisms.
