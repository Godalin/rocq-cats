From Cats Require Export Graph.Core.
From Cats.Set Require Export Morphism.

(** * Graph Maps

    A vertex function fixes both endpoints of each target edge.
    The action on edges is already a respectful map. *)

(** * 图映射

    顶点函数确定每条目标边的两个端点。边上的作用本身就是保相等映射。 *)

(** The vertex function can be fixed before choosing the edge maps. *)

(** 可以先固定顶点函数，再选取边映射。 *)

Definition VtxMap (G H : Graph) := G → H.

Identity Coercion vtx_map_fun : VtxMap >-> Funclass.

(** Map edges between the specified endpoint images. *)

(** 将边映到指定端点的像之间。 *)

Minks.Mixin HasEdgeMap {G H : Graph} (f : VtxMap G H)
  :=
  { edge_map {x y : G} : EdgeSet x y →r EdgeSet (f x) (f y)
  }.

(** A graph map acts on vertices by application and on edges by [edge_map]. *)

(** 图映射通过函数应用作用于顶点，通过 [edge_map] 作用于边。 *)

Minks.Struct GraphMap (G H : Graph)
  over  vertexMap : VtxMap G H
  with  hasEdgeMap : HasEdgeMap [G, H, vertexMap].

Arguments MakeGraphMap {_ _} _ _.
Arguments GraphMapToVtxMap {_ _} _.
Arguments GraphMap_hasEdgeMap {_ _} _.
Arguments edge_map {_ _ _} _ {_ _}.

Coercion GraphMap_hasEdgeMap : GraphMap >-> HasEdgeMap.

Notation "G '→G' H" := (GraphMap G H)
  (at level 99, right associativity)
  : graph_scope.

(** The graph map acting identically on vertices and edges. *)

(** 在顶点和边上恒等作用的图映射。 *)

Definition GraphId (G : Graph) : G →G G
  := MakeGraphMap (λ x, x) {|edge_map x y := id_resp|}.

(** Compose vertex functions and respectful edge maps. *)

(** 复合顶点函数及保相等边映射。 *)

Definition GraphComp {G H K : Graph} (g : H →G K) (f : G →G H)
  : G →G K
  := MakeGraphMap (λ x, g (f x))
    {|edge_map x y := edge_map g ∘r edge_map f|}.

Infix "∘G" := GraphComp
  (at level 40, left associativity)
  : graph_scope.
