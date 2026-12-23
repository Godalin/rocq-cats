From Cats Require Export Cat.Diagram.CocycleMap.
From Cats.Set.Simplicial Require Export Cocycle.Coskeletal.
From Cats Require Import
  Cat.Presheaf.Sieve.Filling.

(** * Coefficient Maps of Actual Cocycle Models

    Apply the general coefficient action degree by degree. Shape pullback
    compatibility gives naturality. Above dimension three, target
    uniqueness compares the image filler with the selected target filler;
    arbitrary nonunique horn choices are not identified. *)

(** * 实际 Cocycle 模型的系数映射

    逐维应用一般系数作用；形状拉回相容性给出自然性。严格高于三维时，目标
    唯一性比较像填充与选定目标填充，不等同任意的非唯一 horn 选择。 *)

(** ** The Selected Natural Transformation

    Fix two coefficient monoids with independent native sizes and a
    functor between their one-object categories. Both actual models fit
    into the displayed ambient carrier and equality bounds. *)

(** ** 选定自然变换

    固定原生大小独立的两个系数幺半群及其单对象范畴间的函子；两个实际模型
    都容纳在所示环境载体与相等上界中。 *)

Section CoefficientTransformation.
Universes u p.
Context {M N : Monoid} (F : Fct B(M) B(N)).

(** The component retains the mapped cocycle as its native value. *)

(** 分量保留映射后的 cocycle 作为原生值。 *)

Program Definition CocycleCoefficientN
  : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)
  := MakeNat
    {|nt n := MakeFunS_resp
        {|resp_func c := {|lower := TwoCocycleMap F (lower c)|}|}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros x y E. refine {|lower := _|}.
  exact (func_proper (two_cocycle_map_resp F) _ _ (lower E)).
Qed.
Next Obligation.
  intros c. refine {|lower := _|}.
  intros x y z g h. reflexivity.
Qed.

(** The coefficient of a mapped triangle is its image under the supplied
    arrow action, with no choice of preimage or quotient. *)

(** 映射后三角形的系数是给定箭头作用下的像，不选择原像或商。 *)

Lemma cocycle_coefficient_triangle_value
    (c : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) 2)
  : two_cocycle_triangle_value_resp (CocycleCoefficientN 2 c) ≈S
      @fmap _ _ F tt tt (two_cocycle_triangle_value_resp c).
Proof. reflexivity. Qed.

(** Coefficient change sends the selected higher boundary filler to the
    unique target filler of the postcomposed boundary. *)

(** 系数变化将选定高维边界填充送到后复合边界的唯一目标填充。 *)

Lemma cocycle_coefficient_fill (n : nat)
    (b : BoundaryS (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) (S (3 + n)))
  : CocycleCoefficientN (S (3 + n))
      (@coskeletal_fill_resp _ 3 (two_cocycle_IsCoskeletal M) n b) ≈S
    @coskeletal_fill_resp _ 3 (two_cocycle_IsCoskeletal N) n
      (CocycleCoefficientN ∘Nv b).
Proof.
  apply (that (@coskeletal_boundary_universal _ 3
    (two_cocycle_IsCoskeletal N) n (CocycleCoefficientN ∘Nv b)).2).
  exact ((sieve_filler_map (BoundarySieve (S (3 + n)))
    CocycleCoefficientN
    ((@coskeletal_boundary_universal _ 3 (two_cocycle_IsCoskeletal M) n b).1;
      this (@coskeletal_boundary_universal _ 3
        (two_cocycle_IsCoskeletal M) n b).2)).2).
Qed.

End CoefficientTransformation.

(** ** Identity and Composition

    Compare the actual natural transformations in specified natural
    equality; preservation records need not be equal. *)

(** ** 恒等与复合

    按指定自然相等比较实际自然变换，不要求保持性记录相等。 *)

Section TransformationLaws.
Universes u p.

(** Identity coefficients give the identity model map. *)

(** 恒等系数给出恒等模型映射。 *)

Lemma cocycle_coefficient_id {M : Monoid}
  : (CocycleCoefficientN (IdF : Fct B(M) B(M)) :
      (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ _) ≈N IdN.
Proof. intros n c. refine {|lower := _|}. apply two_cocycle_map_id. Qed.

(** Composite coefficients agree with successive actual model maps. *)

(** 复合系数与依次应用的实际模型映射一致。 *)

Lemma cocycle_coefficient_comp {M N P : Monoid}
    (F : Fct B(M) B(N)) (G : Fct B(N) B(P))
  : (CocycleCoefficientN (G ∘F F) :
      (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(P)) ≈N
      (CocycleCoefficientN G ∘Nv CocycleCoefficientN F).
Proof. intros n c. refine {|lower := _|}. apply two_cocycle_map_comp. Qed.

End TransformationLaws.

(** Equal actual coefficient maps are detected by their triangle labels.
    This compares arrow actions, not natural-isomorphism classes of the
    single-object coefficient functors. *)

(** 实际系数映射的相等由三角形标签检测。这里比较箭头作用，不比较单对象
    系数函子的自然同构类。 *)

Lemma cocycle_coefficient_eq_iff@{u p +} {M N : Monoid}
    (F G : Fct B(M) B(N))
  : ((CocycleCoefficientN F :
      (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)) ≈N
        CocycleCoefficientN G) ↔
      (∀ a : M, @fmap _ _ F tt tt a ≈S @fmap _ _ G tt tt a).
Proof.
  split.
  - intros E a.
    exact (func_proper (two_cocycle_triangle_value_resp (M := N))
      _ _ (E 2 (two_cocycle_triangle_resp a))).
  - intros E n c. refine {|lower := _|}.
    intros x y z f g. apply E.
Qed.
