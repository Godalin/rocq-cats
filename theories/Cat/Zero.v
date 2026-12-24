From Cats Require Export
  Cat.Core
  Cat.Terminal.
From Cats Require Import Cat.Induced.

(** * Zero Objects

    Choose a single object with both universal properties.
    The maps to and from it determine a distinguished arrow
    between any two objects. *)

(** * 零对象

    在同一个对象上选定始、终两种泛性质。
    进出这个对象的箭头确定了任意两个对象之间的零态射。 *)

Definition is_zero_obj {C : Cat} (Z : C)
  := is_initial Z ∧ is_terminal Z.

Minks.Mixin HasZeroObj (C : Cat)
  :=
  { ZeroObj : C
  ; zero_obj_universal : is_zero_obj ZeroObj
  }.

Arguments ZeroObj {_ _}.
Arguments zero_obj_universal {_ _}.

(** ** Arrows through a Zero Object

    Use the universal arrows of the same object. Give these
    choices lower priority than direct instances. *)

(** ** 经过零对象的箭头

    使用同一对象的两种泛箭头。直接选定的始、终对象实例优先。 *)

Section ZeroArrows.
Context {C : Cat} `{!HasZeroObj C}.

#[local]
Instance ZeroObj_HasInitial
  : HasInitial C
  :=
  {|hasOpTerminal :=
    Build_HasTerminal (C^op) (@ZeroObj C _)
      (fst zero_obj_universal)
  |}.

#[local]
Instance ZeroObj_HasTerminal
  : HasTerminal C
  :=
  {|Term := ZeroObj
  ; terminal_universal := snd zero_obj_universal
  |}.

(** Factor through the chosen zero object. *)

(** 通过选定的零对象分解。 *)

Definition zero_arrow {X Y : C}
  : Hom X Y
  := ¡ ∘ !.

Lemma zero_arrow_comp {X Y Z : C} (f : Hom X Y)
  : zero_arrow ∘ f ≈ @zero_arrow X Z.
Proof.
  unfold zero_arrow. rewrite comp_assoc.
  apply comp_proper; [reflexivity | exact (term_comp_l f)].
Qed.

Lemma comp_zero_arrow {X Y Z : C} (g : Hom Y Z)
  : g ∘ zero_arrow ≈ @zero_arrow X Z.
Proof.
  unfold zero_arrow. rewrite <- comp_assoc.
  apply comp_proper; [exact (init_comp_r g) | reflexivity].
Qed.

(** Any factorization through a zero object yields the same
    arrow, even if a different zero object was chosen. Only
    initiality of the intermediate object is needed here. *)

(** 经过任何零对象分解都给出同一条零态射，即使它与选定的零对象不同。
    这里对中间对象只需始性。 *)

Lemma zero_arrow_factor {X Y Z : C} (H : is_initial Z)
    (f : Hom X Z) (g : Hom Z Y)
  : g ∘ f ≈ zero_arrow.
Proof.
  transitivity (@zero_arrow Z Y ∘ f).
  - apply comp_proper; [| reflexivity].
    transitivity (H Y).1.
    + apply (H Y).2. exact I.
    + symmetry. apply (H Y).2. exact I.
  - apply zero_arrow_comp.
Qed.

End ZeroArrows.

#[export]
Existing Instance ZeroObj_HasInitial | 100.
#[export]
Existing Instance ZeroObj_HasTerminal | 100.

(** Inducing a category preserves a zero object whenever the
    object map selects it. No inverse map is needed. *)

(** 若对象映射选中了零对象，诱导范畴便继承它的泛性质，
    无需给出对象映射的逆。 *)

Definition InducedCat_zero {C : Cat} {O : Type}
    (j : O → C) (Z : O) (H : is_zero_obj (j Z))
  : @is_zero_obj (InducedCat O j) Z
  := ((λ X, fst H (j X)), (λ X, snd H (j X))).
