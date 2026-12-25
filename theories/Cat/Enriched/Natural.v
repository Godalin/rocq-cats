From Cats Require Export Cat.Enriched.Functor.
From Cats Require Import Cat.Monoidal.Coherence.

#[local]
Open Scope monoidal_scope.

(** * Enriched Natural Transformations

    A component is a generalized element with domain the unit.
    Naturality compares maps on the whole hom object, without
    assuming that global elements detect equality. *)

(** * 富集自然变换

    分量是以张量单位为定义域的广义元素。
    自然性比较整个 Hom 对象上的箭头，无需假设全局元素能检测相等。 *)

Minks.Mixin IsEnrichedNatural {V : Cat} `{!HasMonoidal V}
    {C D : EnrichedCat V} (F G : EnrichedFct C D)
    (t : ∀ X : C, Hom 𝐈 (enriched_hom (F X) (G X)))
  :=
  { enriched_naturality (X Y : C)
    : enriched_comp (F X) (F Y) (G Y)
        ∘ (t Y ⊗ enriched_fmap F X Y) ∘ λ⁻¹[enriched_hom X Y]
      ≈ enriched_comp (F X) (G X) (G Y)
        ∘ (enriched_fmap G X Y ⊗ t X) ∘ ρ⁻¹[enriched_hom X Y]
  }.

Minks.Struct EnrichedNat {V : Cat} `{MV : !HasMonoidal V}
    {C D : EnrichedCat V} (F G : EnrichedFct C D)
  over  enrichedComponents
        : (∀ X : C, Hom 𝐈 (enriched_hom (F X) (G X)))
  with  isEnrichedNatural
        : IsEnrichedNatural [V, MV, C, D, F, G, enrichedComponents].

Arguments MakeEnrichedNat {_ _ _ _ _ _} _ _.
Arguments enriched_naturality {_ _ _ _ _ _} _ {_} _ _.

(** The identity components are the enriched units. *)

(** 恒等变换的分量就是富集单位。 *)

#[program]
Definition IdEnrichedN {V : Cat} `{!HasMonoidal V}
    {C D : EnrichedCat V} (F : EnrichedFct C D)
  : EnrichedNat F F
  := MakeEnrichedNat (λ X : C, enriched_id (F X))
    {|enriched_naturality := _|}.
Next Obligation.
  transitivity (enriched_fmap F X Y).
  - rewrite <- (comp_id_r (enriched_id (F Y))),
      <- (comp_id_l (enriched_fmap F X Y)).
    rewrite tensor_map_comp, <- comp_assoc, enriched_unit_l.
    rewrite tensor_map_unitor_l, comp_assoc.
    rewrite (snd (tensor_unitor_l _).2.2).
    rewrite !comp_id_r, comp_id_l. reflexivity.
  - symmetry.
    rewrite <- (comp_id_r (enriched_id (F X))),
      <- (comp_id_l (enriched_fmap F X Y)).
    rewrite tensor_map_comp, <- comp_assoc, enriched_unit_r.
    rewrite tensor_map_unitor_r, comp_assoc.
    rewrite (snd (tensor_unitor_r _).2.2).
    rewrite !comp_id_r, comp_id_l. reflexivity.
Qed.
