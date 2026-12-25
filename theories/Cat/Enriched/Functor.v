From Cats Require Export Cat.Enriched.Core.

#[local]
Open Scope monoidal_scope.

(** * Enriched Functors

    The hom maps live in the common base. They preserve units
    and composition as equations of arrows in that base. *)

(** * 富集函子

    Hom 之间的映射是共同基底中的箭头。
    保持单位和复合的条件都用基底中的态射相等表述。 *)

Minks.Mixin HasEnrichedF {V : Cat} `{!HasMonoidal V}
    (C D : EnrichedCat V) (F : C → D)
  :=
  { enriched_fmap (X Y : C)
    : Hom (enriched_hom X Y) (enriched_hom (F X) (F Y))
  ; enriched_fmap_id (X : C)
    : enriched_fmap X X ∘ enriched_id X ≈ enriched_id (F X)
  ; enriched_fmap_comp (X Y Z : C)
    : enriched_fmap X Z ∘ enriched_comp X Y Z
      ≈ enriched_comp (F X) (F Y) (F Z)
        ∘ (enriched_fmap Y Z ⊗ enriched_fmap X Y)
  }.

Minks.Struct EnrichedFct {V : Cat} `{MV : !HasMonoidal V}
    (C D : EnrichedCat V)
  over  enrichedObjectsMap : (C → D)
  with  hasEnrichedF
        : HasEnrichedF [V, MV, C, D, enrichedObjectsMap].

Arguments MakeEnrichedFct {_ _ _ _} _ _.
Arguments enriched_fmap {_ _ _ _} _ {_} _ _.
Arguments enriched_fmap_id {_ _ _ _} _ {_} _.
Arguments enriched_fmap_comp {_ _ _ _} _ {_} _ _ _.

(** ** Identity and Composition

    Use the identity and composition in the base on each hom. *)

(** ** 恒等与复合

    对每个 Hom 使用基底中的恒等与复合。 *)

Section EnrichedFunctors.
Context {V : Cat} `{!HasMonoidal V}.

#[program]
Definition IdEnrichedF (C : EnrichedCat V)
  : EnrichedFct C C
  := MakeEnrichedFct (λ X : C, X)
    {|enriched_fmap _ _ := id
    ; enriched_fmap_id := _
    ; enriched_fmap_comp := _
    |}.
Next Obligation. apply comp_id_l. Qed.
Next Obligation.
  rewrite tensor_map_id, comp_id_l, comp_id_r. reflexivity.
Qed.

Context {A B C : EnrichedCat V}.

#[program]
Definition CompEnrichedF (G : EnrichedFct B C)
    (F : EnrichedFct A B)
  : EnrichedFct A C
  := MakeEnrichedFct (λ X : A, G (F X))
    {|enriched_fmap X Y :=
      enriched_fmap G (F X) (F Y) ∘ enriched_fmap F X Y
    ; enriched_fmap_id := _
    ; enriched_fmap_comp := _
    |}.
Next Obligation.
  rewrite comp_assoc, enriched_fmap_id. apply enriched_fmap_id.
Qed.
Next Obligation.
  rewrite comp_assoc, enriched_fmap_comp, <- comp_assoc.
  rewrite enriched_fmap_comp, comp_assoc, tensor_map_comp.
  reflexivity.
Qed.

End EnrichedFunctors.
