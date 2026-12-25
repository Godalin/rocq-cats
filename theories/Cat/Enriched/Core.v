From Cats Require Export Cat.Monoidal.Monoidal.

#[local]
Open Scope monoidal_scope.

(** * Enriched Categories

    Fix a monoidal base [V]. Each hom is an object of [V].
    Composition takes the later arrow on the left, so no
    symmetry or closed structure is required. *)

(** * 富集范畴

    固定幺半基底 [V]。每个 Hom 都是 [V] 中的对象。
    复合时后作用的箭头放在左侧，无需对称性或闭结构。 *)

Minks.Mixin HasEnrichedCat (V : Cat) `{!HasMonoidal V}
    (O : Type)
  :=
  { enriched_hom : O → O → V
  ; enriched_id (X : O) : Hom 𝐈 (enriched_hom X X)
  ; enriched_comp (X Y Z : O)
    : Hom (enriched_hom Y Z ⊗ enriched_hom X Y)
        (enriched_hom X Z)
  ; enriched_unit_l (X Y : O)
    : enriched_comp X Y Y ∘ (enriched_id Y ⊗ id)
      ≈ λ[enriched_hom X Y]
  ; enriched_unit_r (X Y : O)
    : enriched_comp X X Y ∘ (id ⊗ enriched_id X)
      ≈ ρ[enriched_hom X Y]
  ; enriched_assoc (W X Y Z : O)
    : enriched_comp W X Z ∘ (enriched_comp X Y Z ⊗ id)
      ≈ enriched_comp W Y Z ∘ (id ⊗ enriched_comp W X Y)
        ∘ α[enriched_hom Y Z; enriched_hom X Y; enriched_hom W X]
  }.

(** Pack the objects and their enrichment over a fixed base. *)

(** 在固定基底上打包对象类型及其富集结构。 *)

Minks.Struct EnrichedCat (V : Cat) `{MV : !HasMonoidal V}
  over  enrichedObjects : Type
  with  hasEnrichedCat : HasEnrichedCat [V, MV, enrichedObjects].

Arguments MakeEnrichedCat {_ _} _ _.
Arguments EnrichedCat_hasEnrichedCat {_ _} _.
Arguments enriched_hom {_ _ _ _} _ _.
Arguments enriched_id {_ _ _ _} _.
Arguments enriched_comp {_ _ _ _} _ _ _.
Arguments enriched_unit_l {_ _ _ _} _ _.
Arguments enriched_unit_r {_ _ _ _} _ _.
Arguments enriched_assoc {_ _ _ _} _ _ _ _.
