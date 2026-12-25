From Cats Require Export
  Cat.Enriched.Functor
  Cat.Monoidal.Monoid.

#[local]
Open Scope monoidal_scope.

(** * Endomorphisms and One-Object Enrichment

    Endomorphisms at any object form a monoid in the base.
    Conversely, a monoid gives a category on [unit]. Both
    constructions retain the supplied unit and multiplication. *)

(** * 自态射与单对象富集

    任一对象的自态射在基底中构成幺半群对象。
    反过来，幺半群对象给出以 [unit] 为对象类型的富集范畴。
    两个构造都保留给定的单位和乘法。 *)

Section EnrichedEndomorphisms.
Context {V : Cat} `{!HasMonoidal V}.

#[program]
Definition EnrichedEnd (C : EnrichedCat V) (X : C)
  : MonoidObj V
  := MakeMonoidObj (enriched_hom X X)
    {|monoid_obj_unit := enriched_id X
    ; monoid_obj_mul := enriched_comp X X X
    ; isMonoidObj :=
      {|monoid_obj_unit_l := _
      ; monoid_obj_unit_r := _
      ; monoid_obj_assoc := _
      |}
    |}.
Next Obligation. apply enriched_unit_l. Qed.
Next Obligation. apply enriched_unit_r. Qed.
Next Obligation. apply enriched_assoc. Qed.

#[program]
Definition MonoidObjEnrichedCat (A : MonoidObj V)
  : EnrichedCat V
  := MakeEnrichedCat unit
    {|enriched_hom _ _ := A
    ; enriched_id _ := e[A]
    ; enriched_comp _ _ _ := m[A]
    ; enriched_unit_l := _
    ; enriched_unit_r := _
    ; enriched_assoc := _
    |}.
Next Obligation. exact (monoid_obj_unit_l (isMonoidObj A)). Qed.
Next Obligation. exact (monoid_obj_unit_r (isMonoidObj A)). Qed.
Next Obligation. exact (monoid_obj_assoc (isMonoidObj A)). Qed.

(** The hom map at a chosen object preserves the endomorphism
    monoid. No uniqueness of objects is needed. *)

(** 富集函子在指定对象上的 Hom 映射保持自态射幺半群，
    无需假设对象唯一。 *)

Definition EnrichedEndMap {C D : EnrichedCat V}
    (F : EnrichedFct C D) (X : C)
  : MonoidHomS (EnrichedEnd C X) (EnrichedEnd D (F X)).
Proof.
  exists (enriched_fmap F X X). split.
  - exact (enriched_fmap_id F X).
  - exact (enriched_fmap_comp F X X X).
Defined.

(** In the other direction a monoid homomorphism acts on
    every hom object by its underlying arrow. *)

(** 反过来，幺半群同态以其底层箭头作用在每个 Hom 对象上。 *)

#[program]
Definition MonoidHomEnrichedF {A B : MonoidObj V}
    (f : MonoidHomS A B)
  : EnrichedFct (MonoidObjEnrichedCat A) (MonoidObjEnrichedCat B)
  := MakeEnrichedFct (λ _, tt)
    {|enriched_fmap _ _ := f.1
    ; enriched_fmap_id := _
    ; enriched_fmap_comp := _
    |}.
Next Obligation. exact (fst f.2). Qed.
Next Obligation. exact (snd f.2). Qed.

End EnrichedEndomorphisms.
