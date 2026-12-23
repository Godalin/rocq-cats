From Cats.Set Require Import Morphism Constant.

(* Composition requires no category or coherent-family structure. *)
Section CompositionLevels.
Universes a b c d e f l.
Constraint Set < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < e.
Constraint e < f.
Constraint f < l.

Definition implicit_high_equality
    {X : SetC@{a d}} {Y : SetC@{b e}} {Z : SetC@{c f}}
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := comp_resp p q.

Definition explicit_high_equality
    (X : SetC@{a d}) (Y : SetC@{b e}) (Z : SetC@{c f})
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := @comp_resp@{l l l l c f l l a d b e} X Y Z p q.

Definition implicit_low_equality
    {X : SetC@{d a}} {Y : SetC@{e b}} {Z : SetC@{f c}}
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := comp_resp p q.

Definition explicit_low_equality
    (X : SetC@{d a}) (Y : SetC@{e b}) (Z : SetC@{f c})
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := @comp_resp@{l l l l f c l l d a e b} X Y Z p q.

Definition explicit_mixed_levels
    (X : SetC@{a f}) (Y : SetC@{e b}) (Z : SetC@{c d})
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := @comp_resp@{l l l l c d l l a f e b} X Y Z p q.

Fail Definition retired_universe_instance
    (X : SetC@{a d}) (Y : SetC@{b e}) (Z : SetC@{c f})
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := @comp_resp@{l l l l l l a d b e c f l l l} X Y Z p q.

Example actual_composition_rewrite {X Y Z : SetC}
    (p : Y →r Z) (q r : X →r Y) (H : (q : X →S Y) ≈S r)
  : (p ∘r q : X →S Z) ≈S (p ∘r r).
Proof. intros x. cbn. rewrite (H x). reflexivity. Qed.

End CompositionLevels.

(* The target equality itself may be the upper bound of all map data. *)
Section TightComposition.
Universes a b c d e f.
Constraint Set < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < e.
Constraint e < f.

Definition target_equality_at_bound
    (X : SetC@{a d}) (Y : SetC@{b e}) (Z : SetC@{c f})
    (p : Y →r Z) (q : X →r Y)
  : X →r Z
  := @comp_resp@{f f f f c f f f a d b e} X Y Z p q.

End TightComposition.

From Stdlib Require Import Bool.

(* Relation witnesses are data; composition uses the selected maps on them. *)
Program Definition Tokens : SetC
  := MakeSetC unit {|set_equiv _ _ := bool|}.
Next Obligation. split; red; intros; exact false. Defined.

Program Definition Flip : Tokens →r Tokens
  := MakeFunS_resp {|resp_func x := x; resp_proper := λ x y h, negb h|}.
Program Definition Keep : Tokens →r Tokens
  := MakeFunS_resp {|resp_func x := x; resp_proper := λ x y h, h|}.
Program Definition Select (b : bool) : Tokens →r Tokens
  := MakeFunS_resp {|resp_func x := x; resp_proper := λ x y h, b|}.

Example double_flip_false
  : func_proper (Flip ∘r Flip) tt tt false = false.
Proof. reflexivity. Qed.
Example double_flip_true
  : func_proper (Flip ∘r Flip) tt tt true = true.
Proof. reflexivity. Qed.
Example selected_false
  : func_proper (Select false ∘r Keep) tt tt true = false.
Proof. reflexivity. Qed.
Example selected_true
  : func_proper (Select true ∘r Keep) tt tt true = true.
Proof. reflexivity. Qed.
Example selected_witnesses_differ
  : func_proper (Select false ∘r Keep) tt tt true
      <> func_proper (Select true ∘r Keep) tt tt true.
Proof. discriminate. Qed.
Example same_underlying_maps
  : (Select false ∘r Keep) ≈f (Select true ∘r Keep).
Proof. intros x. exact true. Qed.

From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From CatsTests.dtt Require Import UnitModel.

(* Nonconstant decoding inspects native equality; the source proof is opaque. *)
Definition ConstantCode := @const_resp BoolS BoolS true.
Lemma opaque_source_eq : false = false.
Proof. reflexivity. Qed.
Definition composition_boundary
  := func_proper (ConstantCode ∘r Neg) false false opaque_source_eq.

Example composite_transport_native
  : transpS Decode composition_boundary false = false.
Proof. reflexivity. Qed.
Example composite_transport_true_native
  : transpS Decode composition_boundary true = true.
Proof. reflexivity. Qed.

(* Explicit category applications retain independent carrier/equality sizes. *)
Section SetCategoryLevels.
Universes a b c.
Constraint Set < a.
Constraint a < b.
Constraint b < c.

Definition set_category_high_equality : Cat@{c b b b b}
  := SetCat@{a b c b}.
Definition set_category_low_equality : Cat@{c b b b b}
  := SetCat@{b a c b}.

Fail Definition retired_category_instance : Cat
  := SetCat@{a b c b c c c}.
End SetCategoryLevels.

(* Total-map sections use coherence without equating selected base witnesses. *)
Definition TokenFamily := ConstFamS Tokens BoolS.
Program Definition token_total (choice : bool) : Tokens →r SigS Tokens TokenFamily
  := MakeFunS_resp {|resp_func x := (x; true)|}.
Next Obligation. exists choice. reflexivity. Defined.

Example section_total_native (choice : bool)
  : section_of_total TokenFamily (token_total choice) tt = true.
Proof. reflexivity. Qed.
Example section_total_coherent (choice witness : bool)
  : transpS TokenFamily (x := tt) (y := tt) witness
      (section_of_total TokenFamily (token_total choice) tt)
      ≈S section_of_total TokenFamily (token_total choice) tt.
Proof.
  exact (section_proper (section_of_total TokenFamily (token_total choice))
    (x := tt) (y := tt) witness).
Qed.
Example total_base_witnesses_differ
  : (func_proper (token_total false) tt tt true).1
      <> (func_proper (token_total true) tt tt true).1.
Proof. discriminate. Qed.
