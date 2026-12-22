From elpi Require Import elpi.
From Minks Require Import Spec Component Flat.

(** * Minimal packed views of registered keys

    Select a single field and its dependencies from the checked layout.
    A rename shares its original record and never introduces a key. *)

Elpi File minks.keyview lp:{{
  % Preserve the spelling except for an initial ASCII lowercase letter.
  pred view-title i:id, o:id.
  view-title K N :-
    L is size K, Initial is substring K 0 1, H is rhc Initial,
    if (H >= 97, H =< 122) (First is chr (H - 32)) (First = Initial),
    N is "View" ^ First ^ substring K 1 (L - 1).

  % Use the record's module path even inside a Section. An independent
  % key can have the same spelling as a previously published rename.
  pred local-name i:inductive, i:id, o:gref.
  local-name Owner Name R :-
    coq.gref->path (indt Owner) Path, coq.locate-all Name Matches,
    std.mem Matches (loc-gref R), coq.gref->path R Path, !.

  pred public-name i:inductive, i:id, i:gref, o:id.
  public-name Owner Key Origin Name :-
    view-title Key Base,
    if (local-name Owner Base V)
      (if (published-view V (key-view _ _ _ Slot))
        (if (projection-origin Slot Origin) (Name = Base) (coq.env.fresh-global-id Base Name))
        (coq.error "Key view name already in use:" Base))
      (Name = Base).

  % No eta expansion. Copy the complete application interface, including
  % generalized and implicit parameters, onto each transparent alias.
  pred transparent-name i:id, i:gref, o:gref.
  transparent-name Name Ref (const C) :-
    coq.env.global Ref Head,
    (@univpoly! => coq.env.add-const Name Head _ @transparent! C),
    coq.arguments.implicit Ref Modes,
    if (Modes = []) true (@global! => coq.arguments.set-implicit (const C) Modes).

  % The selector remains uniform for a custom projection or a primary
  % base whose stored field has the name View...To... .
  pred publish-view i:inductive, i:id, i:id, i:inductive, i:gref, i:(key-view -> prop).
  publish-view Owner Name Key I P K :-
    field-name Name Key Field,
    if (local-name Owner Name R) true (transparent-name Name (indt I) R),
    if (local-name Owner Field F)
      (if (F = P ; published-view R (key-view _ F I P)) true
        (coq.error "Key view projection already in use:" Field))
      (transparent-name Field P F),
    Info = key-view R F I P,
    if (published-view R Info) (K Info)
      (record-fact (published-view R Info), published-view R Info => K Info).

  % No previous layout can contain a fresh origin. Its first owner
  % is the only possible exact match. Otherwise use the same closure
  % as a bare key request and pack it once in original layout order.
  typeabbrev pack-view (pred i:id, i:list comp, i:(inductive -> list gref -> prop)).
  pred minimal-record i:pack-view, i:inductive, i:list comp, i:comp, i:gref, i:id,
      i:(inductive -> gref -> prop).
  minimal-record Pack I Cs C P Name K :-
    key-descriptor P (triple _ (quadruple Id _ _ Deps) _),
    std.partition Cs (c\ sigma src\ c = comp [origin src] _ _ _ _ _,
      std.mem [Id | Deps] (pr src _)) Closed Rest,
    if (Rest = []) (K I P)
      (Pack Name Closed (j\fields\ sigma selected\
         std.mem {std.zip Closed fields} (pr C selected), K j selected)).

  % Keep each new origin available to later renames in this command.
  pred key-views i:pack-view, i:inductive, i:list comp, i:list (pair comp gref), i:prop.
  key-views _ _ _ [] K :- K.
  key-views Pack I Cs [pr C P | Rows] K :-
    if (C = comp [origin P] _ _ _ _ _, projection-identity P (pr P Key))
      (public-name I Key P Name,
       minimal-record Pack I Cs C P Name (j\f\
         publish-view I Name Key j f (info\
           record-fact (published-view P info),
           published-view P info => key-views Pack I Cs Rows K)))
      (key-views Pack I Cs Rows K).

  % Index each written rename and its view together. Intermediate
  % spellings still designate the original field after another rename.
  pred publish-alias i:inductive, i:list (pair comp gref), i:id.
  publish-alias I Rows Alias :-
    std.mem Rows (pr C (const P)), std.mem {comp-spellings C} Alias, !,
    C = comp [origin Ref] _ _ _ _ _,
    key-view-of Ref (key-view _ _ J F),
    record-fact (field-alias Alias P),
    public-name I Alias Ref Name,
    publish-view I Name Alias J F (_\ true).

  % Reuse the resolved origins, including dependencies introduced by the
  % same with batch. The original variables keep their checked field types.
  pred publish-keys i:pack-view, i:inductive, i:list comp, i:list id.
  publish-keys Pack I Cs Renames :-
    minks.stored-projections I Ps,
    std.map2 Cs Ps (c\p\r\ sigma key h head x ty src\
      c = comp _ key h head x ty, projection-origin p src,
      r = pr (comp [origin src] key h head x ty) p) Rows,
    std.map Rows (r\c\ r = pr c _) Layout,
    key-views Pack I Layout Rows (std.forall Renames (publish-alias I Rows)).
}}.
