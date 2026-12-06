From elpi Require Import elpi.
From Minks Require Spec.

(** * Search from a determined packed source

    Try a packed projection without leaving its source as a new goal. *)

Elpi Tactic minks.project.
Elpi Accumulate Plugin "minks.projection-search".
Elpi Accumulate lp:{{
  % The final binder is the pack; preceding binders are header parameters.
  pred apply-projection i:term, i:term, o:term, o:term.
  apply-projection Head (prod _ _ B) Pack T :-
    coq.mk-app Head [Arg] Applied,
    if (B Arg = prod _ _ _) (apply-projection Applied (B Arg) Pack T)
      (Pack = Arg, T = Applied).

  solve (goal Ctx _ Ty _ [trm Projection] as G) [] :-
    coq.safe-dest-app Ty Head _, coq.env.global Target Head,
    coq.env.global Ref Projection, minks.projection-enabled Ref Target,
    coq.typecheck Projection Signature ok,
    apply-projection Projection Signature Pack Candidate,
    coq.typecheck Candidate Ty ok,
    if (coq.ltac.collect-goals Candidate [] []) true (
      (std.mem Ctx Entry, (Entry = decl Local _ _ ; Entry = def Local _ _ _) ;
       coq.env.section-variables Vars, std.mem Vars V, coq.env.global (const V) Local),
      coq.unify-eq Pack Local ok,
      coq.ltac.collect-goals Candidate [] []),
    refine.typecheck Candidate G [].
  solve _ _ :- coq.ltac.fail 0 "No determined Minks projection source".
}}.

Ltac minks_project projection := elpi minks.project ltac_term:(projection).
