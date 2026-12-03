From Cats Require Export
  Instance.Set.Simplicial.Cocycle.MapRecovery.

(** * Homotopy Inverses and Natural Inverses of Cocycle Maps

    Rigidity turns each actual inverse homotopy into a natural inverse
    equation. Conversely, endpoint replacement turns an inverse equation
    into an actual constant-cylinder homotopy. No Kan choices are needed. *)

(** * Cocycle 映射的同伦逆与自然逆

    刚性将每个实际逆同伦化为自然逆方程。反之，端点替换将逆方程化为实际
    常值柱同伦，不需要 Kan 选择。 *)

(** ** Equality Homotopies

    Fix coefficient monoids and independent ambient sizes. Endpoint
    replacement keeps the constant cylinder while changing its boundary. *)

(** ** 相等同伦

    固定系数幺半群及独立环境大小。端点替换保留常值柱，同时改变其边界。 *)

Section EqualityHomotopy.
Universes u p.
Context {M N : Monoid}.
Let X : Fct (Δ^op) SetCat@{u p _ _} := Z²(M).
Let Y : Fct (Δ^op) SetCat@{u p _ _} := Z²(N).

(** Natural equality gives an actual homotopy, retaining the constant
    cylinder of the first map and replacing only its endpoint laws. *)

(** 自然相等给出实际同伦，保留第一映射的常值柱，仅替换端点律。 *)

Definition cocycle_equal_homotopy (a b : X ⇒ Y) (E : a ≈N b)
  : SimplicialHomotopy a b.
Proof.
  refine (HomotopyChangeEndpoints (SimplicialConstantHomotopy a) _ E).
  reflexivity.
Defined.

End EqualityHomotopy.

(** ** Two-Sided Inverse Candidates

    Fix two coefficient models. Both actual homotopies and natural inverse
    laws retain the same candidate inverse map. *)

(** ** 双侧逆候选

    固定两个系数模型，实际同伦与自然逆律均保留同一个候选逆映射。 *)

Section CocycleEquivalence.
Universes u p.
Context {M N : Monoid}.
Let X : Fct (Δ^op) SetCat@{u p _ _} := Z²(M).
Let Y : Fct (Δ^op) SetCat@{u p _ _} := Z²(N).

(** An actual two-sided inverse candidate, with neither inverse nor
    homotopy witness quotiented or replaced by a Prop-only assertion. *)

(** 实际双侧逆候选；逆映射与同伦见证均不取商，也不换成仅 Prop 的断言。 *)

Definition is_cocycle_homotopy_equiv (a : X ⇒ Y) : Type
  := ∃ b : Y ⇒ X,
      (SimplicialHomotopy (b ∘Nv a) (IdN : X ⇒ X) *
       SimplicialHomotopy (a ∘Nv b) (IdN : Y ⇒ Y))%type.

(** Keep the candidate's same inverse; rigidity supplies its natural laws. *)

(** 保留候选的同一个逆，由刚性提供自然逆律。 *)

Definition cocycle_homotopy_equiv_is_iso (a : X ⇒ Y)
    (H : is_cocycle_homotopy_equiv a)
  : @is_iso (FctCat (Δ^op) SetCat@{u p _ _}) X Y a.
Proof.
  destruct H as [b [L R]]. exists b. split.
  - exact (fst (cocycle_all_map_homotopy_iff _ _) (cocycle_homotopy_map_step L)).
  - exact (fst (cocycle_all_map_homotopy_iff _ _) (cocycle_homotopy_map_step R)).
Defined.

(** Keep the chosen natural inverse and construct both actual cylinders. *)

(** 保留选定自然逆，并构造两份实际柱。 *)

Definition cocycle_is_iso_homotopy_equiv (a : X ⇒ Y)
    (H : @is_iso (FctCat (Δ^op) SetCat@{u p _ _}) X Y a)
  : is_cocycle_homotopy_equiv a.
Proof.
  exists H.1. split.
  - exact (cocycle_equal_homotopy (H.1 ∘Nv a) IdN (fst H.2)).
  - exact (cocycle_equal_homotopy (a ∘Nv H.1) IdN (snd H.2)).
Defined.

(** Expose the componentwise natural-isomorphism view of the same inverse. *)

(** 暴露同一逆的逐分量自然同构视图。 *)

Definition cocycle_homotopy_equiv_nat_iso (a : X ⇒ Y)
    (H : is_cocycle_homotopy_equiv a)
  : a ⦂ X ≅N Y
  := is_iso_nat_iso a (cocycle_homotopy_equiv_is_iso a H).

(** A specified family of natural inverses also supplies actual homotopies. *)

(** 指定的自然逆族也提供实际同伦。 *)

Definition cocycle_nat_iso_homotopy_equiv (a : X ⇒ Y) (H : a ⦂ X ≅N Y)
  : is_cocycle_homotopy_equiv a
  := cocycle_is_iso_homotopy_equiv a (nat_iso_is_iso a H).

(** Equivalence of candidates, without equality of the inverse records. *)

(** 候选的等价，不要求逆记录相等。 *)

Lemma cocycle_homotopy_equiv_iff (a : X ⇒ Y)
  : is_cocycle_homotopy_equiv a ↔ a ⦂ X ≅N Y.
Proof.
  split; [apply cocycle_homotopy_equiv_nat_iso | apply cocycle_nat_iso_homotopy_equiv].
Qed.

End CocycleEquivalence.
