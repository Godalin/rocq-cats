From Stdlib Require Import
  Arith.PeanoNat.
From Cats.Data.Nat Require Export
  Domain.
From Cats.DomainTheory.Recursive Require Export
  Lambda.

#[local]
Existing Instance NatDomain_HasBottom.

(** * A Nontrivial Scott Model

    Start the tower with the ideal completion of the natural
    numbers. Projection to stage zero distinguishes the images
    of zero and one, so the two Church booleans cannot coincide. *)

(** * 非平凡的 Scott 模型

    以自然数的理想完备化为塔的首层。投影到第零层就能区分
    零和一的像，因此两个丘奇布尔值的解释不相等。 *)

Definition NatScottModel
  : DCPO
  := DInfinity NatDomain.

Definition NatScottModel_iso
  : NatScottModel ≅[DCPOCat] ScottExp NatScottModel NatScottModel
  := DInfinity_iso NatDomain.

Lemma NatScottModel_distinct
  : ¬ closed_value NatScottModel_iso (church true)
      ≈S closed_value NatScottModel_iso (church false).
Proof.
  pose (e := embed (DInfinity_seed NatDomain)).
  apply (church_distinct NatScottModel_iso (e (finite_stage (S O)))
    (e (finite_stage O))).
  intro h.
  pose proof (DInfinity_seed_reflect NatDomain _ _ h) as p.
  pose proof (fst (principal_order (P := NatPoset) (S O) O)
    (leq_of_equiv _ _ p)) as q.
  destruct (Nat.nle_succ_diag_l O (nat_le_to_le q)).
Qed.
