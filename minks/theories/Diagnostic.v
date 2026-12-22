From elpi Require Import elpi.
From Minks Require Import Spec Component Flat.

(** * Read-only component resolution

    A query checks supplied values against the requested telescope.
    Native instance selection requires an explicit key. The query
    never registers evidence or asks Rocq to construct a target pack. *)

Elpi Command minks.diagnose.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate File minks.component.
Elpi Accumulate File minks.flat.
Elpi Accumulate lp:{{
  % An export projects the residual fields of its original structure.
  % Read their origins there, never from the names of the Class fields.
  pred slots i:inductive, o:list (pair gref field-names).
  slots I Rows :- struct-spec I _ _, !, field-classes I Rows.
  slots I Rows :-
    mixin-combination (indt I) _ _ Remaining _,
    std.map Remaining (r\s\ sigma k p\ r = pr k p, s = pr (const p) (field-names k [])) Rows.

  % A label is for reporting only. Identity and the value at the
  % application's actual indices determine whether a candidate fits.
  kind offer type.
  type offer gref -> term -> string -> offer.
  type infer gref -> offer.
  kind outcome type.
  type supplied string -> outcome.
  type missing outcome.
  type blocked, incompatible, ambiguous list string -> outcome.

  % Fixed arguments are already evidence. Recover their identities from
  % the exporting layout, never by looking up their unqualified names.
  % A packed base precedes these arguments and supplies its own fields.
  pred fixed-offers i:inductive, i:list term, o:list offer.
  fixed-offers I Args Os :-
    mixin-combination (indt I) Base Keys [pr _ P | _] _, !,
    minks.stored-slot (const P) (pr Owner _), field-classes Owner Fields,
    N is {std.length Args} - {std.length Keys},
    std.split-at N Args Prefix Values,
    std.map2 Keys Values (k\v\o\ sigma f\
      std.mem Fields (pr f (field-names k _)),
      o = offer {projection-origin f} v {coq.term->string v}) Fixed,
    if (Base = some B)
      (std.rev Prefix [X | _], coq.typecheck X Ty ok,
       offers B Ty X {coq.term->string X} Packed, std.append Packed Fixed Os)
      (Os = Fixed).
  fixed-offers _ _ [].

  pred offers i:inductive, i:term, i:term, i:string, o:list offer.
  offers I Ty X Label Os :-
    slots I Rows, coq.safe-dest-app Ty _ Args,
    fixed-offers I Args Fixed,
    (parent-inputs I Args => field-values I X Vs),
    std.map2 Rows Vs (r\v\o\ sigma p k\ r = pr p (field-names k _),
      o = offer {projection-origin p} v {calc (Label ^ "." ^ k)}) Stored,
    std.append Fixed Stored Os.

  % Only an explicit request for this key may invoke native instance
  % selection. Check a fully instantiated class goal, never a pack.
  % Reject residual goals, including any that Rocq has shelved.
  pred select-slot i:list offer, i:gref, i:term, o:outcome, o:option term.
  select-slot Os P Ty Result Selected :-
    std.filter Os (o\ o = offer P _ _) Matches,
    if (Matches = [], std.mem Os (infer P), head-ref Ty Ref, coq.TC.class? Ref,
        coq.ltac.collect-goals Ty [] [],
        (@keepunivs! => coq.elaborate-skeleton _ Ty V ok),
        coq.ltac.collect-goals V [] [], coq.typecheck V Ty ok)
      (Result = supplied {calc ("instance " ^ {coq.term->string V})}, Selected = some V)
      (choose Matches Ty Result Selected).

  % Collapse repeated paths to the same witness by Rocq conversion.
  % A matching type alone never identifies a role.
  pred choose i:list offer, i:term, o:outcome, o:option term.
  choose [] _ missing none :- !.
  choose Os Ty Result Selected :-
    std.filter Os (o\ sigma v t\ o = offer _ v _, coq.typecheck v t ok,
      coq.unify-leq t Ty ok) Valid,
    if (Valid = [offer _ V Label | Rest])
      (if (std.forall Rest (o\ sigma w\ o = offer _ w _, coq.unify-eq V w ok))
        (Result = supplied Label, Selected = some V)
        (Result = ambiguous {labels Valid}, Selected = none))
      (Result = incompatible {labels Os}, Selected = none).

  pred labels i:list offer, o:list string.
  labels Os Ls :- std.map Os (o\l\ o = offer _ _ l) Ls.

  % Instantiate each constructor binder immediately. A missing value is
  % represented by an Elpi name only. Introducing it with @pi-decl would
  % put the requirement itself in Rocq's instance search context.
  pred check-slots i:list (pair gref field-names), i:term, i:list offer,
      i:list (pair term id), o:list (pair id outcome).
  check-slots [] _ _ _ [].
  check-slots [pr F (field-names Key _) | Keys] (prod _ Ty B) Os Holes
      [pr Key Result | Rest] :-
    std.map-filter Holes (h\k\ sigma x\ h = pr x k, occurs x Ty) Unmet,
    if (Unmet = [])
      (select-slot Os {projection-origin F} Ty Result Selected)
      (Result = blocked Unmet, Selected = none),
    if (Selected = some V)
      (check-slots Keys (B V) Os Holes Rest)
      (pi x\ check-slots Keys (B x) Os {std.append Holes [pr x Key]} Rest).

  pred explain i:outcome, o:string.
  explain (supplied L) L.
  explain missing "missing".
  explain (blocked Ks) S :- S is "blocked by " ^ {std.string.concat ", " Ks}.
  explain (incompatible Ls) S :- S is "incompatible: " ^ {std.string.concat ", " Ls}.
  explain (ambiguous Ls) S :- S is "ambiguous: " ^ {std.string.concat ", " Ls}.

  % A transparent key view has the same fields as its backing structure.
  pred layout i:term, o:term.
  layout T Ty :-
    if (head-ref T (const C), packed-ref (const C) _)
      (coq.reduction.lazy.whd_all T Ty) (Ty = T).

  pred argument-term i:argument, o:term.
  argument-term (trm T) T :- coq.ltac.collect-goals T [] [].
  argument-term (str Name) T :- coq.locate Name R, coq.env.global R T.

  % A source type introduces a fresh, arbitrary value for the duration
  % of this query. A supplied term retains its actual projections.
  pred sources i:list argument, i:list gref, i:list offer, i:(list offer -> prop).
  sources [] _ Os K :- K Os.
  sources [str "using", str Key, Arg | Rest] Keys Os K :- !,
    reference-key Key _ P,
    std.assert! (std.mem Keys P) ("No such requirement in the target: " ^ Key),
    if (Arg = str "auto") (O = infer P)
      (argument-term Arg V, coq.typecheck V _ ok, O = offer P V {coq.term->string V}),
    sources Rest Keys {std.append Os [O]} K.
  sources [Arg | Rest] Keys Os K :-
    argument-term Arg T, coq.typecheck T Ty ok, coq.term->string T Label,
    if (Ty = sort _)
      (layout T Applied, head-ref Applied (indt I),
       @pi-decl `source` Applied x\ sigma values\ offers I Applied x Label values,
        sources Rest Keys {std.append Os values} K)
      (layout Ty Applied, head-ref Applied (indt I), offers I Applied T Label Values,
       sources Rest Keys {std.append Os Values} K).

  pred diagnose i:list argument, o:list (pair id outcome).
  diagnose [Target, str "from", First | Rest] Rows :-
    argument-term Target T, coq.typecheck-ty T _ ok, layout T Ty,
    head-ref Ty (indt I), slots I Keys, constructor-fields I Ty Fields,
    std.map Keys (r\p\ sigma f\ r = pr f _, projection-origin f p) Origins,
    sources [First | Rest] Origins [] (os\ check-slots Keys Fields os [] Rows).

  diagnose [Target, str "using" | Rest] Rows :-
    diagnose [Target, str "from", str "using" | Rest] Rows.

  main Args :-
    std.assert! (diagnose Args Rows)
      "Usage: Minks.Resolve Target from Source ... [using key (value) | using key auto]. Supply fully applied structures or relative interfaces.",
    std.map Rows (r\l\ sigma k o\ r = pr k o, l is "  " ^ k ^ " <- " ^ {explain o}) Lines,
    if (std.forall Rows (r\ r = pr _ (supplied _))) (Status = "complete") (Status = "incomplete"),
    Args = [Target | _], argument-term Target T,
    Title is {coq.term->string T} ^ " (" ^ Status ^ ")",
    coq.say {std.string.concat "\n" [Title | Lines]}.
}}.
Elpi Accumulate Db minks.flat.db.
