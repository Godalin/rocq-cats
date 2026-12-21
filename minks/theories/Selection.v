From elpi Require Import elpi.

(** * Selecting a legal assignment

    Struct supplies all well-typed argument tuples. Mixin also tracks
    the heads left fresh by each feasible sharing plan. The commands
    retain their own candidate generation and error messages. *)

Elpi File minks.selection lp:{{
  kind selection-policy type.
  type unique-legal, maximal-sharing selection-policy.

  kind choice-result type -> type.
  type chosen A -> choice-result A.
  type no-choice choice-result A.
  type ambiguous-choice list A -> choice-result A.

  % Compare fresh heads by strict inclusion. Two incomparable sets remain
  % candidates even when one is shorter.
  pred fewer-fresh i:list B, i:list B.
  fewer-fresh A B :- not (A = B), std.forall A (h\ std.mem! B h).

  % Struct requires one legal tuple. Mixin first discards assignments
  % dominated by a plan with a strictly smaller set of fresh heads.
  pred select-candidate i:selection-policy, i:list (pair (list B) A), o:choice-result A.
  select-candidate unique-legal Cs R :- winners Cs R.
  select-candidate maximal-sharing Cs R :-
    std.filter Cs (c\ sigma f\ c = pr f _,
      not (std.exists Cs (d\ sigma g\ d = pr g _, fewer-fresh g f))) Best,
    winners Best R.

  % Preserve ties for diagnostics. Enumeration order cannot break them.
  pred winners i:list (pair (list B) A), o:choice-result A.
  winners [] no-choice :- !.
  winners [pr _ X] (chosen X) :- !.
  winners Cs (ambiguous-choice Xs) :- std.map Cs (c\x\ c = pr _ x) Xs.
}}.
