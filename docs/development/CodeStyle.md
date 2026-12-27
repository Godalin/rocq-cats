# Rocq source layout

Use this guide for new and edited Rocq code, including tests. Examples
assume the surrounding module or section. For the choice of parameters
and components, see the [mathematical interface guide](HierarchyDevelopment.md).

## Layout at a glance

Apply these decisions in order.

1. **Separate the parts of a declaration.** Even a short definition has
   a header, a result line and a body line. Omit only the parts absent
   from the source. A shorter name never removes a required break.
2. **Group by mathematical role.** Keep parameters of the same kind
   on one line whenever possible. Move the group as a whole before
   splitting it. Preserve hand-reviewed groupings within these rules.
3. **Fit each part to the page.** Aim for **68 display columns** in
   code and comments. Use **69–72** to keep a group or short expression
   intact. Reflow longer lines unless an indivisible token or a literal
   whose contents must be preserved prevents it. Count indentation and
   comment delimiters. Chinese characters and full-width punctuation
   occupy two columns each.

Use spaces. The counts below are relative to the enclosing command.

| Part | Indent | Break |
| --- | ---: | --- |
| Declaration or multiline proof boundary | 0 | Start at the left margin, including inside a section |
| Continued declaration binders | 4 | Move an entire group to the next line first |
| Continued `Context` binders | 2 | Between groups of assumptions |
| Result `:` and direct body `:=` | 2 | Always before each marker on a named declaration |
| Minks clauses | 2 | Before each clause, then align list entries |
| Proof body | 2 | Add two per nested level |
| Term notation | 2 | Before each of `:=`, `(at level …)` and `: …_scope` |
| Nested record literal | +2 | Relative to the outer opening delimiter or separator |

The declaration rule applies to the outer syntax. Colons in binders,
record fields, local terms and named arguments follow their own syntax.
Short local `Let` bindings and short proofs may stay inline.

Use one space around infix operators and after a comma or semicolon in
ordinary terms. Keep projections and suffixes tight (`f.1`, `C^op`).
Follow the public notation's spacing for brackets, e.g. `≈[X,Y]`,
`T[M]` and `α[X; Y; Z]`. Spaces inside a notation's quoted grammar or
`format` string affect parsing or printing. Review them separately.

## Module organization

Prefer one file per mathematical topic. Use sections for successive
layers of the same construction and avoid sibling files that repeat
the topic name as a prefix. When a dependency would create a cycle,
place the shared definitions with the weaker structure that supports
them. For example, [Binoidal.v](../../theories/Cat/Monoidal/Binoidal.v)
defines centrality, and [Center.v](../../theories/Cat/Monoidal/Center.v)
constructs the center and its monoidal structure.

Use one blank line between independent declarations. Keep a statement
with its proof and a `Program` construction with its obligations. Group
related `Arguments` commands together. Within a section, introduce shared
assumptions before their first use.

In `theories/`, introduce each section with separate English and Chinese
coqdoc blocks, in that order. Leave a blank line after each block and
before a comment following a field. Wrap prose at natural boundaries in
each language. Use English alone in tests and tooling. See
[section openings](ExportRequirements.md#section-openings).

## Declaration groups

List modules below a grouped `Require Import` or `Require Export`,
one per line. Group imports by role and use `Export` for the parent
interface that clients should inherit.

### Parameter groups

Read the binders in their declared order. Apply the same rules to
declarations, `Context`, Minks headers and fields, and long sequences
of `∀` or `λ` binders.

- Keep peers together, such as source and target categories, their
  class instances, parallel functors, endpoints, maps or paired laws.
  Peers can have different types. Group names with a common type and
  binder kind when introducing them, as in `{X X' Y Y' : C}`.
- Keep a short ambient group beside the name. When the next group
  would overflow, move **all** of it to a fresh line. If it fits there
  within 72 columns, keep it together. Avoid leaving the first member
  on the previous line or the last member alone on the next.
- If a group still overflows, split it into smaller units, such as
  source and target data or corresponding pairs. Break between whole
  binders first. For a single long binder, wrap its type at a logical
  boundary, two spaces deeper.
- Indent continued parameters four spaces, or two for `Context`.
  Keep the original binder order, explicitness, class markers and
  dependencies when formatting. Grouping never requires reordering
  arguments or combining independently bound types.

In [Functor.v](../../theories/Cat/Monoidal/Functor.v), both monoidal
instances move together. The two maps also share a line.

```coq
Lemma lax_tensor_natural {C D : Cat}
    `{MC : !HasMonoidal C} `{MD : !HasMonoidal D}
    (L : LaxMonoidalFct C D)
    {X X' Y Y' : C} (f : Hom X X') (g : Hom Y Y')
  : φ₂[L; X'; Y'] ∘ (fmap L f ⊗ fmap L g)
    ≈ fmap L (f ⊗ g) ∘ φ₂[L; X; Y].
Proof.
  exact (nat_naturality
    (lax_tensorN (LaxMonoidalFct_hasLaxMonoidalF L)) (f, g)).
Qed.
```

The same convention keeps functors and transformations in pairs.

```coq
Definition HCompN {C D E : Cat}
    {G G' : Fct D E} {F F' : Fct C D}
    (β : G ⇒ G') (α : F ⇒ F')
  : (G ∘F F) ⇒ (G' ∘F F')
  := (β ∘Nr F') ∘Nv (G ∘Nl α).

Context {C D : Cat}
  {F : Fct C D} {G : Fct D C}
  (A : F ⊣ G).
```

### Universes and argument declarations

Keep an explicit universe instance attached to its name. When a
header is long, move the ordinary binders first. Group related
universe names and wrap a list of constraints after commas. Preserve
their order and all explicit bounds.

In `Arguments` declarations use `_` for argument slots, keeping the braces,
scopes and reduction marks that give the declaration its meaning. At a call
site a named argument such as `(obj := F)` can identify the needed datum.
For example, `Arguments MonoidObj_hasMonoidObj {_ _} _.` leaves the bundle explicit.
Keep short registration commands such as `Existing Instance`,
`Canonical` and `Coercion` on one line. Wrap long lists between names.

## Minks declarations

For a `Minks.Mixin` body, put `:=` on its own line. Align the opening
`{`, successive `;` and closing `}` at two spaces. A short field can
include its type. For a multiline field, put `:` or `::` and any computed
body `:=` at four spaces. Keep field-local notation beside its field.

```coq
Minks.Mixin HasMagma (S : SetC)
  :=
  { bop : S → S → S
  ; bop_proper
    :: Proper ([≈S] ==> [≈S] ==> [≈S]) bop
  }.
```

Start each `over` or `extends` clause on a new line, indented two spaces
from the declaration. Keep the first base or parent on that line. If the
list wraps, break after a comma and align with the first entry.

Leave two spaces after `over` and `with`, one after `extends` and
`exports`. Align later entries with the first. Start `exports` on its
own line. Keep an ordered key list together when possible. A long
component type starts with `:` two spaces beyond the component name.
Keep [default projection names](HierarchyDevelopment.md#components-and-shared-choices).
Use `as` only to rename an inherited key.

```coq
Minks.Struct Magma@{u p l}
  over  baseSet : SetC@{u p}
  with  hasMagma : HasMagma@{l u p}.

Minks.Struct Rng
  extends Semigroup
  with  hasMagma as hasMul,
        [hasAdd, isAddAssoc, hasZero, hasNeg, isAddComm]
          : HasAbGroup [baseSet],
        isDistrib : IsDistributive [baseSet, hasAdd, hasMul].

Minks.Struct MonoidalCat
  extends SemigroupalCat, PremonoidalCat
  exports HasMonoidal [category].
```

## Types and terms

End a `Definition` or `Instance` header after the name and binders.
Keep short attributes and modifiers such as `Global` and `Program`
with the command. A long attribute can occupy the preceding line.
Start the result-type `:` and definition-body `:=` on separate lines,
each indented two spaces, even for a single identifier. Keep this
layout for named statements such as `Lemma`, `Theorem` and `Example`,
recursive definitions and `Canonical` declarations with a body.
For an inferred type, go straight to the body line. For a proof,
end the result line with a period and start `Proof.` at the margin.

```coq
Global Instance MonoidForgetF_HasFreeObj
  : HasFreeObj U
  := FreeObjOfUniversal U FreeMonoid letter_resp letters_universal.

Definition FreeMonoidF
  : Fct SetCat MonoidCat
  := FreeFct U.

Definition VectorSpaceCat (K : Field)
  := ModuleCat K.
```

Short section-local `Let` bindings may keep their type beside the name,
as in [Word.v](../../theories/Set/Category/Word.v).

```coq
Let U : Fct MonoidCat (SetCat@{u u _ _})
  := MonoidForgetF.
```

### Wrapping expressions

Keep short equations on one line. For a longer expression, break at
the outermost useful boundary first.

1. Start a new line with the relation (`=`, `≈`, etc.) or connective.
2. If one side is still long, break before `∘` or the corresponding
   operator. Indent the continuation two spaces beyond that side's
   enclosing line. Keep sibling factors at the same depth.
3. Within an application, move related arguments together, just as
   for binders. Break between complete groups first. Keep pairs,
   projections, named arguments and bracket notation together. Avoid
   padding based on the length of a keyword or identifier.

```coq
Lemma tensor_assoc_pentagon (W X Y Z : C)
  : α[W; X; Y ⊗ Z] ∘ α[W ⊗ X; Y; Z]
    ≈ (W ⊲ α[X; Y; Z])
      ∘ (α[W; X ⊗ Y; Z] ∘ (α[W; X; Y] ⊳ Z)).
Proof. exact (assoc_pentagon W X Y Z). Qed.
```

Start a direct term immediately after `:=`. A multiline record may open
on the next line. In a multiline `match`, align the branches and `end`
at the indentation of the line introducing the match. Keep `=>` with
the pattern. An `Inductive` or `CoInductive` with an initial bar starts
with `:=| Constructor`. Align later constructor bars with that bar.

```coq
Definition BoundarySieve (n : nat)
  : Sieve Δ n
  := match n with
  | 0 => EmptySieve Δ 0
  | S m => @GeneratedSieve Δ (S m) (Ordinal (S m))
      (λ _, m) (λ i, δ[m; i])
  end.
```

If an application starts after `:` or `:=`, indent additional
arguments two spaces beyond the head of the application.

```coq
Global Instance nat_whisker_l_proper {C D E : Cat}
    (G : Fct D E) {F F' : Fct C D}
  : Proper (NatEq ==> NatEq)
      (@WhiskerLN C D E G F F').

Theorem adj_unit_universal {X Y} (g : Hom X (G Y))
  : is_unique (λ f, fmap G f ∘ adj_unit X ≈ g)
      (unadjunct g).
```

## Proof steps

Keep short steps belonging to one phase together, such as
`intros X. exists id.`. Split before a longer `change`, `exact`,
`apply` or a new proof phase. Use two-space proof nesting; do not build
column alignment around the spelling or width of a bullet. Wrap long
`rewrite` lists at commas, retaining coherent groups of laws together.
Use the same equation breaks in intermediate goals as in statements.

```coq
assert (H : ⟨const[Y2] (f x), id⟩ ∘ g
  ≈ (f × g) ∘ ⟨const[X2] x, id⟩).
```

```coq
Next Obligation. intros X. exists id.
  split; cbn; apply comp_id_l.
Defined.
```

A whole short proof can remain `Proof. ... Qed.` or a one-line obligation.
Once the body spans lines, put `Qed.` or `Defined.` on its own line.
The first short step may stay after `Proof.` or `Next Obligation.`;
one tactic per line is not compulsory.

When a single `exact` makes an obligation long, give the opening, the
indented tactic and the closing their own lines. Keep the witness pair
together when it fits. Adjacent short obligations can stay on one line.

```coq
Next Obligation. exact (unitor_l f; unitor_l_iso f). Defined.
Next Obligation.
  exact (associator f g h; associator_iso f g h).
Defined.
```

## Proof transparency

Use `Qed` for laws whose statements suffice to use them. This includes
`Proper`, preservation of identities and composition, naturality, coherence,
and universal-property equations or uniqueness proofs used to rewrite.
With `Program`, close these obligations individually and keep the enclosing
structure transparent when its data projections compute.

Use `Defined` for functions and witnesses whose bodies consumers need to
reduce, such as inverse arrows, mediators, preimages, and selected data
projected from `sig` or `sigT`. Classify the particular obligation by how it
is used. A `Type`-valued Hom equality may serve solely as a rewrite rule.
A proof in `Prop` may still drive dependent transport or be needed for
conversion or guardedness. Document such a dependency near the proof and
check the affected reduction or client.

For a witness used by dependent transport, transparency alone is not enough:
a rewrite-generated equality or a wrapper can obstruct reduction. Check an
actual term in a nonconstant family, retaining an abstract source equality
witness when relevant. See the [migration workflow](MinksMigration.md#5-migrate-construction-proofs-notation-and-registrations)
for proof laws and computational witnesses.

Audit transparency changes in small batches. Build affected consumers and
exercise relevant rewriting, instance search, strict universes and concrete
reduction. Compare timing with the same targets, toolchain and cache
conditions. Keep `Unset Transparent Obligations` experiments local and
verify which automatically solved obligations still need reduction.
See [issue #47](https://github.com/Godalin/rocq-cats/issues/47).

## Notation precedence

Use the grammar of the corresponding Rocq operation. A smaller level binds
more tightly. The reference declarations are in `Corelib.Init.Notations`
(arithmetic and relations) and `Corelib.Program.Basics` (function composition).

| Family | Examples in Cats | Level | Associativity |
| --- | --- | ---: | --- |
| Closed bracket forms | `id[X]`, `≈[X,Y]`, `lmap[P; f]` | 0 | Closed |
| Projection-like suffixes | `C^op`, `P^od` | 1 | Postfix |
| Ordinary composition, multiplication and quotients | `∘`, `∘r`, `∘Pr`, `∘₁`, `∘CoK[Q]`, `⋅`, `•`, `⧸` | 40 | Left, as for Rocq’s `∘` and `*` |
| Horizontal 2-cell composition | `⋆` | 48 | Left |
| Vertical 2-cell composition | `∘₂` | 49 | Right |
| Cell types | `→₁`, `⇒₂` | 50 | None |
| Addition | `+S`, `+`, `+ₕ` | 50 | Left, as for `+` |
| Equality, inequivalence and order | `≈`, `≉`, `≈S`, `≈f`, `≈N`, `≈₀`, `≈₁`, `≈₂`, `⊆R`, `≲Sub`, `≤`, `≤[P]` | 70 | None, as for `=`, `<>` and `<=` |
| Isomorphism between two objects or functors | `≅`, `≅[C]`, `≅N` | 70 | None |

A specialized infix equality uses level 70 in every scope. Give its
printing variants the same precedence. For example, `f ∘r g ≈f h ∘r k`
compares two composites, and `f ∘r g ∘r h` groups as `(f ∘r g) ∘r h`.
A chain of comparisons requires its own mathematical interpretation and
grammar. For higher-dimensional composition, preserve the relative binding
of horizontal and vertical operations and keep both tighter than equality.

When introducing a family or changing its grammar, update this table and
check an unparenthesized expression in an importing module.

## Notation and records

Use brackets when a public term notation takes a selected object, boundary
or other explicit data. Keep Rocq's `@` for explicit application of a name.
For ordinary term `Notation` and `Infix`, end the header after the
quoted pattern. Even a short interpretation starts on the next line
with `:=`. Align `:=`, `(at level …)` and `: …_scope` at two spaces.
Break long modifier lists after commas and indent continuations two
more spaces. Give the precedence explicitly when declaring grammar.
A `Reserved` declaration has no interpretation.
Numeral and string notations use Rocq's primitive grammar. Give them a scope
without a precedence modifier. Named abbreviations and tactic notation use
their own grammar. A record field's `where` interpretation uses the
precedence in its reserved grammar.
Use level 0 for closed bracket notation and level 1 for new projection-like
postfix notation. For an existing precedence, group terms explicitly when
needed to avoid Rocq's deprecated level tolerance.

```coq
Notation "'id[' X ']'"
  := (@id _ X)
  (at level 0, format "id[ X ]")
  : hom_scope.

Infix "∘Nh"
  := HCompN
  (at level 50, left associativity)
  : cat_scope.
```

Use public notation for operations in statements, terms and proofs. Put it in
the module introducing the operation; inherit it through the appropriate
export. A short `where` following a record field makes reserved notation
available in subsequent fields. Declare its public interpretation once after
the record. Break a field-local scope onto the next line, indented two spaces
beyond `where` or `and`. Keep postfix notation tight in use, e.g. `C^op`.
Resolve precedence warnings at their declaration; scope a warning attribute
to the individual notation when the chosen precedence requires it.

### Record literals

Prefer a short constructor for a single-field wrapper. For a multiline
literal, put the first field immediately after `{|`. Align the separators
`;` and the closing `|}` with the opening delimiter. Give the closing
delimiter its own line.

Keep the outer field name and `:=` together. Each nested literal adds
one two-space step from the outer `{|` or `;`. This puts the inner
`{|` directly below the field name. Return to the outer indentation
after the inner `|}`. See [Yoneda.v](../../theories/Cat/Coend/Yoneda.v).

```coq
#[program]
Definition RestrictedInclusionF
  : Fct RestrictedCat C
  := MakeFct
    {|fobj := j
    ; fmap _ _ := underlying R
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := underlying_id R
      ; fmap_comp _ _ _ := underlying_comp R
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
```

## Algebra notation

Open only the scopes needed by the current module or section.

| Scope | Delimiter | Interpretation |
| --- | --- | --- |
| `algebra_scope` | `%alg` | One operation written as `⋅`, with `1` and `⁻¹` when available |
| `additive_scope` | `%add` | A commutative operation written as `+`, with `0` and unary `-` when available |
| `ring_scope` | `%ring` | Distinct additive and multiplicative operations on the same setoid |
| `linear_scope` | `%lin` | Scalar action `a • x` |

Write `G ⧸ N` for a quotient by a normal subgroup in `%alg` and
`R ⧸ I` for a quotient by a two-sided ideal in `%ring`. In each scope,
`ker[f]` supplies the denominator and `im[f]` denotes the packed image.

Open `additive_scope` locally. Each operation reads a packed projection.

| Form | Bundle | Introduced in |
| --- | --- | --- |
| `x + y` | `CommMagma` | `Algebra.Magma.Commutative` |
| `0` | `CommMonoid` | `Algebra.Monoid.Core` |
| `- x` | `AbGroup` | `Algebra.Group.Abelian` |

On a bare setoid, hand-written canonical packers can recover the bundle
from the available components. When several operations commute, bind
the operands at the intended bundle before combining them. Otherwise
the left operand can change which operation is inferred.
See [the Boolean example](../../tests/algebra/CanonicalPacking.v).

For a ring, use `ring_scope` to write both operations. The independent
`RingOps` view selects `⋅`, `+` and `0` by key. Bind the binary notation
directly to `RingOps_hasMul` and `RingOps_hasAdd`, respectively. In a
commutative ring, `rewrite comm, (comm x y)` turns `x ⋅ y + z` into
`z + y ⋅ x`. If both operations have the same operands, use
`rewrite (comm (hasMagma := RingOps_hasMul R) x y)` to select the product.
Minks registers the immediate views in the same
module and resolves views from other modules such as `Field` on demand.
Use `Semiring_hasOne` for `1` in `%ring` and `%alg` for a standalone
monoid's unit. Negation reads `Rng_hasNeg`
so a second abelian group on the same setoid cannot change the inverse.
Use `%add` for negation on a standalone abelian group. The commutative
parent of a commutative ring carries multiplication. To use `%add` for
its additive group, select the group explicitly with
`(0 + (x : AbGroupOfHasAbGroup R))%add`.
For a magma law on the sum alone, use `MakeMagma R (Ring_hasAdd R)`.
In module theory, open `additive_scope` for vector sums
and `linear_scope` for the action. In `(a + 0) • (x + 0)`, the entire
left operand uses `%ring` and the entire right operand uses `%add`.
Use `%ring` for scalar sums outside the action in this context.

## Object and morphism products

In functor/product theory that mixes object and morphism products, put
`Local Open Scope ob_scope.` after the other local scope openings. This
lets a coerced functor application such as `F (X × Y)` use object notation.
The existing argument scopes of `fmap`, composition and hom equality select
morphism notation for their arrow arguments, so the same formula can use
both products without explicit delimiters. Keep this default local to the
module or section; importing the theory retains the caller's scope choices.

```coq
Local Open Scope ob_scope.

Definition mapped_product {C D : Cat} `{PC : !HasProduct C}
    (F : Fct C D) {X Y X' Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : Hom (F (X × Y)) (F (X' × Y'))
  := fmap F (f × g).
```

The tensor notation `⊗` follows the same object and morphism scope rule.
For example, `F (X ⊗ Y)` uses the chosen object tensor, while
`fmap F (f ⊗ g)` uses the corresponding joint arrow map.
An isolated `Check (f ⊗ g)%hom` requests the arrow interpretation.

A bare morphism product outside an argument with a known hom scope may
still need `%hom`. Give new operation arguments their mathematical scopes
through their types or `Arguments`, and keep bundle-owned choices explicit
where multiple choices share a category. Scope defaults choose notation;
the supplied terminal/product evidence still determines the construction.

## Review before building

Review the edited declarations and their immediate clients. Leave
unrelated source alone. Settle formatting before expensive validation.

- Scan the left edge for headers, binders, results, bodies and proof
  boundaries. Check the shortest declarations too.
- Check each parameter break. If a group fits on a fresh line, keep
  it together. Check the corresponding arguments at call sites.
- Check long equations, applications, nested records and proof branches
  as complete blocks. Review widths in display columns.
- Run `git diff --check` for whitespace errors. Inspect the actual diff
  for layout and unintended changes to notation strings, comments or
  tokens. Follow the [testing guide](Testing.md) for affected targets.
