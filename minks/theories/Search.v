From elpi Require Import elpi.
From Minks Require Spec.

(** * Search from a packed source

    First try a determined source. Only a stored field can use the
    guarded fallback. Interface extractions require a determined source.
    Each route checks the named projection hint in the current scope.
    This lets [Remove Hints] disable one projection without disabling
    another projection of the same component. *)

Elpi Tactic minks.project.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.projection-search".
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate lp:{{
  % The final binder is the pack; preceding binders are header parameters.
  pred apply-projection i:term, i:term, o:term, o:term, o:term.
  apply-projection Head (prod _ A B) Source Pack T :-
    coq.mk-app Head [Arg] Applied,
    if (B Arg = prod _ _ _) (apply-projection Applied (B Arg) Source Pack T)
      (Source = A, Pack = Arg, T = Applied).

  % Reduction may have marked the primitive projection as unfolded.
  pred primitive-constant i:projection, o:constant.
  primitive-constant P C :- coq.env.primitive-projection? P C _, !.
  primitive-constant P C :-
    coq.primitive.projection-unfolded Q P,
    coq.env.primitive-projection? Q C _.

  % A complete stored projection in a goal argument can name a source
  % even when another argument presents its base through a different view.
  pred index-source i:term, i:term, o:term.
  index-source Source Ty Value :-
    coq.safe-dest-app Source H Params, coq.env.global (indt I) H,
    coq.safe-dest-app Ty _ Args, std.mem Args Arg,
    coq.safe-dest-app Arg Head Inputs, not (var Head),
    (Head = primitive (proj P _), Inputs = [Value], primitive-constant P C ;
     coq.env.global (const C) Head, std.rev Inputs [Value | Prefix],
       std.length Params N, std.length Prefix N),
    minks.stored-slot (const C) (pr I _),
    not (var Value), coq.ltac.collect-goals Value [] [].

  pred prepare-projection i:term, o:term, o:term, o:term.
  prepare-projection Projection Source Pack Candidate :-
    coq.typecheck Projection Signature ok,
    apply-projection Projection Signature Source Pack Candidate.

  % A hole in a goal index must survive in the reduced evidence.
  % Otherwise that index would refer to a discarded pack argument.
  pred index-holes i:term, i:term.
  index-holes Ty Result :-
    coq.ltac.collect-goals Ty Open Shelved,
    if (Open = [], Shelved = []) true (
      coq.ltac.collect-goals Result Active Pending,
      std.append Active Pending Retained,
      std.forall {std.append Open Shelved} (g\ std.exists Retained (same_term g))).

  % Read an already supplied interface without trying to assemble it.
  pred supplied-interface i:term, o:term.
  supplied-interface Pack Value :-
    coq.typecheck Pack T ok, coq.safe-dest-app T Head _,
    coq.env.global (indt I) Head, declared (indt I) (relative _),
    minks.interface-values (indt I) Refs,
    std.mem Refs (const C), coq.env.global (const C) Value,
    coq.typecheck Value T ok.

  % Accept a solved projection or try local and Section values as its
  % source. A candidate must close all goals, including shelved ones.
  pred select-source i:list (pred), i:term, i:term.
  select-source Ctx Pack Candidate :-
    if (coq.ltac.collect-goals Candidate [] []) true (
      (std.mem Ctx Entry, (Entry = decl Local _ _ ; Entry = def Local _ _ _) ;
       coq.env.section-variables Vars, std.mem Vars V, coq.env.global (const V) Local ;
       supplied-interface Pack Local),
      coq.unify-eq Pack Local ok,
      coq.ltac.collect-goals Candidate [] []).

  % Preserve ordinary inference first. On failure, supply a known source
  % before unification and check the whole dependent type, including the
  % base and every other input. Never synthesize a pack on this route.
  pred direct-projection i:list (pred), i:term, i:term, i:term, i:term.
  direct-projection Ctx Ty _ Pack Candidate :-
    coq.typecheck Candidate Ty ok, select-source Ctx Pack Candidate, !.
  direct-projection _ Ty Source Pack Candidate :-
    index-source Source Ty Value, Pack = Value,
    coq.typecheck Candidate Ty ok, coq.ltac.collect-goals Candidate [] [].

  % A residual projection of an unknown interface must keep its own
  % assembly cut. For a known source, skip only a stored field that
  % the direct hint selects on that very pack. Commit to its first
  % source before comparing, since a later one may be different.
  pred delegated i:list (pred), i:term, i:bool, i:gref, i:term.
  delegated Ctx Ty Closed Target (app [primitive (proj P _), E]) :-
    primitive-constant P C,
    minks.projection-enabled (const C) Target,
    if (var E) true (
      Closed = tt, coq.ltac.collect-goals E [] [],
      registered-origin (const C) _ _,
      coq.env.global (const C) Projection,
      prepare-projection Projection Source Pack Candidate,
      direct-projection Ctx Ty Source Pack Candidate, !,
      same_term E Pack).

  % The first hint requires a determined source. The fallback reduces the
  % evidence before refinement and rejects circular or delegated goals.
  solve (goal Ctx _ Ty _ [trm Projection | Mode] as G) Goals :-
    coq.safe-dest-app Ty Head _, coq.env.global Target Head,
    coq.env.global Ref Projection, minks.projection-enabled Ref Target,
    % Matching the fallback can itself instantiate open indices.
    if (Mode = [_ | _], coq.ltac.collect-goals Ty [] [])
      (Closed = tt) (Closed = ff),
    prepare-projection Projection Source Pack Candidate,
    if (Mode = []) (direct-projection Ctx Ty Source Pack Candidate,
                    Result = Candidate, Goals = []) (
      coq.typecheck Candidate Ty ok,
      % In particular p (MakeS ... ?p ...) is just the original problem.
      not (var Pack),
      coq.reduction.lazy.whd_all Candidate Result,
      not (var Result), not (delegated Ctx Ty Closed Target Result),
      index-holes Ty Result),
    % Do not request witnesses for unused fields of an intermediate pack.
    refine.typecheck Result G Goals.
  solve _ _ :- coq.ltac.fail 0 "No progressing Minks projection".
}}.
Elpi Accumulate Db minks.flat.db.

Ltac minks_project projection := elpi minks.project ltac_term:(projection).
Ltac minks_progress projection := elpi minks.project ltac_term:(projection) "progress".

(** Register both phases once. At equal priority a later user hint
    precedes the whole phase, even for structures declared after it. *)

#[global] Hint Extern 1 => Spec.minks_direct minks_project
  : typeclass_instances.
#[global] Hint Extern 4 => Spec.minks_fallback minks_progress
  : typeclass_instances.
