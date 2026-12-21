From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Free
  Cat.Diagram.Arrow
  Graph.Shape.

(** These interpretations agree on both vertices but swap the two edges.
    Packing, composition and free extension retain the selected edge map. *)

Section ParallelEdges.

Context {C : Cat} {X Y : C} (f g : Hom X Y).

Let D := ParallelGraphMap f g.
Let E := ParallelGraphMap g f.

Example same_source : D false = E false := eq_refl.
Example same_target : D true = E true := eq_refl.
Example first_label : edge_map D parallel_l = f := eq_refl.
Example swapped_label : edge_map E parallel_l = g := eq_refl.

Example after_composition
  : edge_map (D ∘G GraphId ParallelGraph) parallel_r = g
  := eq_refl.

Example recovered_label
  : edge_map (RestrictGraph (FreeF E)) parallel_r = f
  := eq_refl.

End ParallelEdges.

(** On an abstract map the edge action is indexed by its own vertex map. *)

Section SelectedMap.

Context {G H : Graph} (D : G →G H) {x y : G} (e e' : x →[G] y).

Example selected_map
  : (ltac:(typeclasses eauto) : HasEdgeMap (GraphMapToVtxMap D))
    = GraphMap_hasEdgeMap D
  := eq_refl.

Example selected_endpoints : D x →[H] D y := edge_map D e.

Example rewrite_edge (E : e ≈S e') : edge_map D e ≈S edge_map D e'.
Proof. rewrite E. reflexivity. Qed.

End SelectedMap.
