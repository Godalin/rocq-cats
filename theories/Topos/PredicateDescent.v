From Cats Require Import
  Cat.Core Cat.Terminal Cat.Product.Core Cat.Exponential.Core
  Cat.Pullback Cat.Morphism
  Topos.Sub Topos.Conjunction Topos.PredicateOrder Topos.Exists
  Topos.BeckChevalley Topos.ImageStability.

(** * Predicate Descent along Epimorphisms

    Fix named terminal, classifier, pullback, product and relative exponential
    choices. Existential quantification descends predicates invariant under a supplied
    kernel pair. All equalities are specified Hom equalities, not identities
    of chosen inverse-image objects or their factors. *)

(** * 沿满态射的谓词下降

    固定具名终对象、分类子、拉回、积及相对指数选择。
    存在量化使给定核对下不变的谓词下降。所有相等均为指定 Hom 相等，
    而非选定逆像对象或其分解因子的原生相等。 *)

Section PredicateDescent.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** Frobenius and the image-truth criterion make the existential counit
    invertible along an epimorphism. *)

(** Frobenius 与像为真判据使沿满态射的存在量词余单位可逆。 *)

Theorem exists_epi_substitution {A B : C} (e : Hom A B) (E : is_epi e)
    (q : Hom B Ω)
  : ∃Ω[e] (q ∘ e) ≈ q.
Proof.
  transitivity (∃Ω[e] ((truth ∘ !) ∧Ω (q ∘ e))).
  - apply exists_predicate_proper; [reflexivity |].
    symmetry. rewrite conjunction_comm, conjunction_top. reflexivity.
  - rewrite exists_predicate_frobenius, <- image_predicate_exists.
    rewrite (epi_image_predicate e E), conjunction_comm, conjunction_top.
    reflexivity.
Qed.

(** ** Supplied Kernel Pairs

    The kernel vertex and mediators come from the given square. No equality
    with the ambient chosen self-pullback is required. *)

(** ** 给定核对

    核顶点和中介来自给定方形，不要求与环境选定自拉回相等。 *)

Section KernelPair.
Context {A B K : C} {e : Hom A B} {u v : Hom K A}
    (H : is_pullback e e K u v) (E : is_epi e).

(** BC compares substitution of the existential image with the original
    invariant predicate, retaining both entailment factors. *)

(** BC 将存在像的代入与原不变谓词比较，保留双向蕴含因子。 *)

Definition predicate_descent_factors (q : Hom A Ω) (Q : q ∘ u ≈ q ∘ v)
  : (((∃Ω[e] q) ∘ e) ⊢Ω q) ∧ (q ⊢Ω ((∃Ω[e] q) ∘ e)).
Proof.
  split.
  - exact (predicate_le_trans (fst (predicate_exists_base_change H q))
      (predicate_le_trans
        (predicate_exists_mono v (fst (classified_sub_congr Q)))
        (predicate_exists_eval v q))).
  - exact (predicate_exists_intro e q).
Defined.

(** Mutual entailment gives the beta equation without epimorphicity. *)

(** 相互蕴含给出无需满性的 β 方程。 *)

Theorem predicate_descent_beta (q : Hom A Ω) (Q : q ∘ u ≈ q ∘ v)
  : (∃Ω[e] q) ∘ e ≈ q.
Proof. exact (fst (predicate_le_eq _ _) (predicate_descent_factors q Q)). Qed.

(** Epimorphic cancellation makes the descended predicate unique. *)

(** 满态消去使下降谓词唯一。 *)

Theorem predicate_descent_unique (q : Hom A Ω) (Q : q ∘ u ≈ q ∘ v)
    (r : Hom B Ω) (R : r ∘ e ≈ q)
  : r ≈ ∃Ω[e] q.
Proof. apply E. rewrite R, (predicate_descent_beta q Q). reflexivity. Qed.

(** Every substituted predicate is invariant under the supplied kernel pair. *)

(** 每个代入谓词在给定核对下不变。 *)

Theorem predicate_descent_invariant (r : Hom B Ω)
  : (r ∘ e) ∘ u ≈ (r ∘ e) ∘ v.
Proof. rewrite !comp_assoc, (fst H). reflexivity. Qed.

(** Descent preserves conjunction of invariant predicates. Cancellation
    compares the substituted predicates, without comparing their factors. *)

(** 下降保持不变谓词的合取。消去比较代入后的谓词，不比较其分解因子。 *)

Theorem predicate_descent_conjunction (q r : Hom A Ω)
    (Q : q ∘ u ≈ q ∘ v) (R : r ∘ u ≈ r ∘ v)
  : ∃Ω[e] (q ∧Ω r) ≈ (∃Ω[e] q) ∧Ω (∃Ω[e] r).
Proof.
  assert (S : (q ∧Ω r) ∘ u ≈ (q ∧Ω r) ∘ v).
  { rewrite !conjunction_comp, Q, R. reflexivity. }
  apply E. rewrite conjunction_comp.
  rewrite (predicate_descent_beta _ S), (predicate_descent_beta q Q),
    (predicate_descent_beta r R). reflexivity.
Qed.

End KernelPair.
End PredicateDescent.
