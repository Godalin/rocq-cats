From elpi Require Import elpi.
From Minks Require Import Spec Component Selection Flat.

(** * Read-only component resolution

    A query checks supplied values against the requested telescope.
    Rocq checks the whole goal independently of component coverage.
    No query registers evidence or declares a packed value. *)

Elpi Command minks.diagnose.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate File minks.component.
Elpi Accumulate File minks.selection.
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
  kind outcome type.
  type supplied string -> outcome.
  type missing outcome.
  type other-key id -> outcome.
  type blocked, incompatible list string -> outcome.
  typeabbrev rows (list (pair id outcome)).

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

  % Native checks reject residual goals, including shelved ones. Keep
  % the requested universe instance and recheck the resulting evidence.
  pred elaborate i:term, i:term, o:term.
  elaborate Input Ty V :-
    coq.ltac.collect-goals Ty [] [],
    (@keepunivs! => coq.elaborate-skeleton Input Ty V ok),
    coq.ltac.collect-goals V [] [], coq.typecheck V Ty ok.

  % Check candidates in isolation. The selected branch replays the
  % check so its universe constraints also govern the remaining fields.
  pred distinct-values i:term, i:list offer, o:list offer.
  distinct-values Ty Os Values :-
    std.fold Os [] (o\seen\next\ sigma v\ o = offer _ v _,
      if (not (coq.typecheck v Ty ok) ;
          std.exists seen (s\ sigma w\ s = offer _ w _, not (not (coq.unify-eq v w ok))))
        (next = seen) (next = [o | seen])) Rev,
    std.rev Rev Values.

  % A class can have several roles. A native projection retains its
  % registered identity. An explicit selection may reuse its value.
  pred inferred i:gref, i:term, o:outcome, o:option term.
  inferred P V Result Selected :-
    if (head-ref V Ref, projection-identity Ref (pr Origin Key), not (Origin = P))
      (Result = other-key Key, Selected = none)
      (Result = supplied {calc ("instance " ^ {coq.term->string V})}, Selected = some V).

  % Each legal value opens a separate continuation of the telescope.
  % Ask Rocq only for an unfilled class, never to repair a bad input.
  pred select-slot i:list offer, i:gref, i:term, o:outcome, o:option term.
  select-slot Os P Ty Result Selected :-
    std.filter Os (o\ o = offer P _ _) Matches,
    if (Matches = [])
      (if (head-ref Ty Ref, coq.TC.class? Ref, elaborate _ Ty V)
        (inferred P V Result Selected)
        (Result = missing, Selected = none))
      (distinct-values Ty Matches Valid,
       if (Valid = []) (Result = incompatible {labels Matches}, Selected = none)
         (std.mem Valid (offer _ V Label), coq.typecheck V Ty ok,
          Result = supplied Label, Selected = some V)).

  pred labels i:list offer, o:list string.
  labels Os Ls :- std.map Os (o\l\ o = offer _ _ l) Ls.

  % Instantiate each constructor binder immediately. A missing value is
  % represented by an Elpi name only. Introducing it with @pi-decl would
  % put the requirement itself in Rocq's instance search context.
  pred check-slots i:list (pair gref field-names), i:term, i:list offer,
      i:list (pair term id), o:rows.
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
  explain (other-key K) S :- S is "missing (instance belongs to " ^ K ^ ")".
  explain (blocked Ks) S :- S is "blocked by " ^ {std.string.concat ", " Ks}.
  explain (incompatible Ls) S :- S is "incompatible: " ^ {std.string.concat ", " Ls}.

  % A transparent key view has the same fields as its backing structure.
  pred layout i:term, o:term.
  layout T Ty :-
    if (head-ref T (const C), packed-ref (const C) _)
      (coq.reduction.lazy.whd_all T Ty) (Ty = T).

  pred argument-term i:argument, o:term.
  argument-term (trm T) T :- coq.ltac.collect-goals T [] [].
  argument-term (str Name) T :- coq.locate Name R, coq.env.global R T.

  % A keyed argument fixes the choice, including when a source already
  % offers a projection. A second spelling cannot select it again.
  pred inputs i:list argument, i:list gref, i:list offer, i:list offer, o:list offer.
  inputs [] _ Fixed Os All :- std.append Fixed Os All.
  inputs [str "using", str Key, Arg | Rest] Keys Fixed Os All :-
    reference-key Key _ P,
    std.assert! (std.mem Keys P) ("No such requirement in the target: " ^ Key),
    std.assert! (not (std.mem Fixed (offer P _ _))) ("Repeated selection: " ^ Key),
    argument-term Arg V, coq.typecheck V _ ok,
    std.filter Os (o\ not (o = offer P _ _)) Remaining,
    inputs Rest Keys [offer P V {coq.term->string V} | Fixed] Remaining All.

  % A source type introduces a hypothetical value for structural
  % comparison. Only actual values are returned for checking casts.
  pred sources i:list argument, i:list gref, i:list offer, i:(list offer -> prop),
      o:list term.
  sources [] _ Os K [] :- K Os.
  sources [str "using" | Args] Keys Os K [] :- !,
    inputs [str "using" | Args] Keys [] Os Selected, K Selected.
  sources [Arg | Rest] Keys Os K Values :-
    argument-term Arg T, coq.typecheck T Ty ok, coq.term->string T Label,
    if (Ty = sort _)
      (layout T Applied, head-ref Applied (indt I),
       @pi-decl `source` Applied x\ sigma fields\ offers I Applied x Label fields,
        sources Rest Keys {std.append Os fields} K Values)
      (layout Ty Applied, head-ref Applied (indt I), offers I Applied T Label Fields,
       Values = [T | More], sources Rest Keys {std.append Os Fields} K More).

  % Compare the unresolved sets by strict inclusion. A blocked field
  % belongs to the residual set, but only its prerequisites can be
  % addressed immediately. Keep witnesses with equal residuals distinct.
  pred residual i:rows, o:list id.
  residual Rows Ks :-
    std.map-filter Rows (r\k\ sigma o\ r = pr k o, not (o = supplied _)) Ks.

  pred plans i:list (pair gref field-names), i:term, i:list offer, o:list rows.
  plans Keys Fields Os Best :-
    % Stay in the caller's Rocq universe context. Across backtracking
    % retain only closed reports, never terms or universe instances.
    new_safe Reports,
    not (check-slots Keys Fields Os [] Rows,
         stash_in_safe Reports (pr {residual Rows} Rows), fail),
    open_safe Reports Candidates,
    select-candidate maximal-sharing Candidates Choice,
    (Choice = chosen R, Best = [R] ; Choice = ambiguous-choice Best).

  pred diagnose i:list argument, o:list rows, o:list term.
  diagnose [Target | Tail] Best Values :-
    argument-term Target T, coq.typecheck-ty T _ ok, layout T Ty,
    head-ref Ty (indt I), slots I Keys, constructor-fields I Ty Fields,
    std.map Keys (r\p\ sigma f\ r = pr f _, projection-origin f p) Origins,
    if (Tail = [str "from", First | Rest]) (Args = [First | Rest])
      ((Tail = [] ; Tail = [str "using" | _]), Args = Tail),
    sources Args Origins [] (os\ plans Keys Fields os Best) Values.

  % Project the actual result of elaboration. Open only the outer
  % record so named witnesses remain visible in constructor arguments.
  pred evidence i:inductive, i:term, i:term, o:list term.
  evidence I Ty V Vs :-
    coq.safe-dest-app Ty _ Args,
    coq.reduction.lazy.whd_all V Normal, coq.safe-dest-app Normal Head Applied,
    if (head-ref Head (indc _))
      (std.drop {std.length Args} Applied Vs)
      (parent-inputs I Args => field-values I V Vs).

  % Run in the caller's context, outside the synthetic source binders.
  % A class hole and a cast of an actual term are different questions.
  pred native i:term, i:list term, o:list string.
  native Ty Values Lines :-
    head-ref Ty (indt I), slots I Keys,
    if (coq.TC.class? (indt I))
      (probe I Keys Ty _ "instance" Lines)
      (std.map Values (x\ls\ probe I Keys Ty x {calc ("cast of " ^ {coq.term->string x})} ls)
        Reports, std.flatten Reports Lines).

  pred probe i:inductive, i:list (pair gref field-names), i:term,
      i:term, i:string, o:list string.
  probe I Keys Ty Input Kind Lines :-
    if (elaborate Input Ty V)
      (evidence I Ty V Vs,
       std.map2 Keys Vs (k\v\l\ sigma key\ k = pr _ (field-names key _),
         l is "  " ^ key ^ " <- " ^ {coq.term->string v}) Fields,
       Lines = [{calc ("Native " ^ Kind ^ ": available")} | Fields])
      (Lines = [{calc ("Native " ^ Kind ^ ": unavailable")}]).

  pred show-plan i:rows, o:list string.
  show-plan Rows Lines :-
    residual Rows Rest,
    std.map-filter Rows (r\k\ sigma o\ r = pr k o,
      (o = missing ; o = incompatible _ ; o = other-key _)) Roots,
    if (Rest = []) (Summary = "complete") (
      Deficit is "unresolved [" ^ {std.string.concat ", " Rest} ^ "]",
      if (Rest = Roots) (Summary = Deficit)
        (Summary is Deficit ^ ", need first [" ^ {std.string.concat ", " Roots} ^ "]")),
    std.map Rows (r\l\ sigma k o\ r = pr k o, l is "  " ^ k ^ " <- " ^ {explain o}) Fields,
    Lines = [Summary | Fields].

  pred query i:list argument, o:list string.
  query [Target | Tail] Lines :-
    argument-term Target T, layout T Ty,
    diagnose [trm T | Tail] Best Values, std.map Best show-plan Reports,
    if (Best = [_]) (Note = "") (Note = " (ambiguous alternatives)"),
    Title is "Structural " ^ {coq.term->string T} ^ Note,
    native Ty Values Native, std.append [Title | {std.flatten Reports}] Native Lines.

  main Args :-
    std.assert! (query Args Lines)
      "Usage: Minks.Resolve Target [from Source ...] [using key (value) ...].",
    coq.say {std.string.concat "\n" Lines}.
}}.
Elpi Accumulate Db minks.flat.db.
