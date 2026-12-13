From Cats.Set Require Export Core.
From Cats.Set Require Import Empty.

(** * Directed Graphs with Sets of Edges *)

(** * 边集为广集的有向图 *)

(** Choose an edge setoid for each pair of vertices. The vertices, edges
    and witnesses of edge equality have independent sizes. *)

(** 为每对顶点选取一个边广集。顶点、边和边相等见证的大小相互独立。 *)

Minks.Mixin HasEdge@{o e p} (V : Type@{o})
  :=
  { EdgeSet : V → V → SetC@{e p}
  ; Edge (x y : V) : Type@{e} := EdgeSet x y
  }.

(** A graph bundles its vertex type with the selected edge setoids. *)

(** 图将顶点类型与选定的边广集打包。 *)

Minks.Struct Graph@{o e p}
  over carrier : Type@{o}
  with  hasEdge as hasEdge : HasEdge@{o e p}.

Declare Scope graph_scope.
Delimit Scope graph_scope with graph.
Open Scope graph_scope.

Notation "x '→[' G ']' y" := (@Edge _ (hasEdge G) x y)
  (at level 50, no associativity, format "x  →[ G ]  y")
  : graph_scope.

(** A total index for generators, retaining their dependent endpoints. *)

(** 生成边的总索引保留其依赖端点。 *)

Definition GraphEdges (G : Graph)
  := ∃ x : G, ∃ y : G, x →[G] y.

(** Discrete graphs have vertices but no generating edges. *)

(** 离散图有顶点而没有生成边。 *)

Definition DiscreteGraph (V : Type) : Graph
  := MakeGraph V {|EdgeSet _ _ := EmptyS|}.
