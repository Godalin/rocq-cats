From Cats Require Import Cat.Core.

(** * Terminal Objects *)

(** * 终对象 *)

(** A candidate [T] is terminal when every object [X] has a unique arrow
    to [T]. For each [X], the witness supplies an actual [h : Hom X T]
    together with uniqueness under specified hom equality. The existential
    lives in [Type], so this property retains a usable arrow. It tests a
    given object; it does not select an object of the category. *)

(** 若每个对象 [X] 到候选对象 [T] 都有唯一箭头，则 [T] 为终对象。每个 [X]
    处的见证提供实际的 [h : Hom X T]，以及指定 Hom 相等下的唯一性。存在类型
    位于 [Type]，因而保留可使用的箭头。这个性质检验给定对象，不负责从范畴
    中选出对象。 *)

Definition is_terminal {C : Cat} (T : C)
  := ∀ X, ∃ h : Hom X T, is_unique_element h.

(** Clients name a [HasTerminal C] instance when they need a chosen
    terminal object. The operation [term] below projects its arrow at [X],
    written [!], and the object is written [1]. Reading these arrows uses
    the supplied witness directly, without an additional choice principle. *)

(** 使用者在需要选定终对象时指定 [HasTerminal C] 实例。下文的 [term] 投影
    其在 [X] 处的箭头，记为 [!]；对象记为 [1]。读取这些箭头直接使用已提供的
    见证，不需要额外的选择原理。 *)

Minks.Mixin HasTerminal (C : Cat)
  :=
  (** [Term] selects the terminal object. *)

  (** [Term] 选出终对象。 *)

  { Term : C
  (** [terminal_universal] supplies a universal arrow to [Term] from every
      object, together with its uniqueness under hom equality. *)

  (** [terminal_universal] 为每个对象提供指向 [Term] 的泛箭头，
      以及 Hom 相等下的唯一性。 *)

  ; terminal_universal : is_terminal Term
  }.

Arguments Term {_ _}.
Arguments terminal_universal {_ _} _.

(** Fix a terminal object in [C] and an object [X]. Its unique arrow from [X]
    is the first projection of the universal property. *)

(** 固定 [C] 的选定终对象和对象 [X]，从泛性质的第一投影取出自 [X] 出发的唯一箭头。 *)

Section ChosenTerminal.
Context {C : Cat} `{HT : !HasTerminal C} {X : C}.

(** The universal arrow to the selected terminal object. *)

(** 指向选定终对象的泛箭头。 *)

Definition term
  : Hom X Term
  := (terminal_universal X).1.

(** The selected terminal arrow satisfies the full uniqueness property. *)

(** 选定终箭头满足完整唯一性性质。 *)

Theorem terminal_arrow_unique
  : is_unique_element term.
Proof. exact (terminal_universal X).2. Qed.

End ChosenTerminal.

Arguments term {_ _ _}.
Arguments terminal_arrow_unique {_ _ _}.

Notation "'1'" := Term
  : ob_scope.
Notation "'!'" := term
  (at level 0)
  : hom_scope.
Notation "'![' X ']'" := (@term _ _ X)
  (at level 0, format "![ X ]")
  : hom_scope.

(** ** Uniqueness of Terminal Objects

    Work in a fixed category [C]. Derive the identity equation for a terminal
    object and compare any two terminal objects by an isomorphism. *)

(** ** 终对象的唯一性

    在固定范畴 [C] 中，导出终对象的恒等方程，并以同构比较任意两个终对象。 *)

Section Terminal.
Context {C : Cat}.

Tactic Notation "elim_terminal" constr(H) "as" ident(h) :=
  let Hh_unique := fresh "H" h "_unique" in
  destruct H as (h & Hh_unique);
  rewrite unique_element_iff in Hh_unique.

(** Any two arrows into a terminal object agree. *)

(** 指向终对象的任意两条平行态射相等。 *)

Lemma terminal_arrow_eq {X T : C}
    (HT : is_terminal T) (f g : Hom X T)
  : f ≈ g.
Proof.
  elim_terminal (HT X) as h.
  transitivity h; [apply Hh_unique | symmetry; apply Hh_unique].
Qed.

(** Every endomorphism of a terminal object equals its identity. *)

(** 终对象的每个自同态射都等于其恒等态射。 *)

Proposition term_id {T : C}
  : is_terminal T
  → ∀ h : Hom T T, h ≈ id.
Proof. intros HT h. apply terminal_arrow_eq. exact HT. Qed.

(** Two terminal objects are isomorphic through their universal arrows. *)

(** 两个终对象通过其泛箭头同构。 *)

Theorem terminal_unique {T1 T2 : C}
  : is_terminal T1 → is_terminal T2
  → T1 ≅ T2.
Proof.
  intros HT1 HT2. exists (HT2 T1).1, (HT1 T2).1.
  split; apply term_id; assumption.
Defined.

End Terminal.

(** Transport terminality along an isomorphism, retaining the transported
    universal arrow and its inverse-based uniqueness proof. *)

(** 沿同构运输终性，保留运输后的泛箭头及由逆给出的唯一性证明。 *)

Definition terminal_iso {C : Cat} {T U : @Ob C}
    (HT : is_terminal T) (i : T ≅ U)
  : is_terminal U.
Proof.
  intros X. destruct (HT X) as [h Hh]. exists (i.1 ∘ h).
  split; [exact I |]. intros k _.
  assert (H : i.2.1 ∘ k ≈ h) by (apply Hh; exact I).
  rewrite <- H, <- comp_assoc, (snd i.2.2), comp_id_l. reflexivity.
Defined.

Notation "X '⦂' '≅' '1'" := (is_terminal X)
  (at level 1)
  : cat_scope.



(** ** Laws of Chosen Terminal Arrows

    Assume a chosen terminal object in [C]. Its unique arrows satisfy
    extensionality and are stable under precomposition. *)

(** ** 选定终箭头的定律

    假定 [C] 具有选定终对象，证明其唯一箭头的外延性及对预合成的稳定性。 *)

Section Terminal.
Context {C : Cat} `{HT : !HasTerminal C}.

(** Every arrow to the selected terminal object equals the universal arrow. *)

(** 指向选定终对象的任意箭头都等于泛箭头。 *)

Proposition term_η {X : C} (h : Hom X 1)
  : h ≈ !.
Proof. apply terminal_arrow_unique. trivial. Qed.

(** Precomposing a terminal arrow gives the terminal arrow from its source. *)

(** 终箭头预合成后仍为其源的终箭头。 *)

Proposition term_comp_l {X Y : C} (h : Hom X Y)
  : ! ∘ h ≈ !.
Proof. rewrite (term_η (! ∘ _)). cato. Qed.

End Terminal.

Hint Resolve terminal_universal : cat.
Hint Resolve term_η : cat.



(** ** Initial Objects *)

(** ** 始对象 *)

(** A chosen initial object, expressed by terminality in the opposite
    category. This mixin stores that same terminal choice, without choosing
    another object or rebuilding the dual universal property. *)

(** 通过反范畴的终性表示的选定始对象。此混入保存同一终对象选择，
    不另选对象或重建对偶泛性质。 *)

Minks.Mixin HasInitial (C : Cat)
  :=
  { hasOpTerminal :: HasTerminal (C^op)
  }.

(** ** Initial Objects by Duality

    Fix a category [C]. Apply the terminal-object theory to its opposite to
    expose initial objects, chosen initial arrows and their laws. *)

(** ** 通过对偶给出始对象

    固定范畴 [C]，将终对象理论用于反范畴，给出始对象、选定始箭头及其定律。 *)

Section Initial.
Context {C : Cat}.

(** Every object receives a unique arrow from this candidate object. *)

(** 候选对象到每个对象都有唯一箭头。 *)

Definition is_initial (X : C)
  := @is_terminal (op C) X.

(** Transport initiality by terminality in the opposite category. *)

(** 在反范畴中沿同构运输终性，得到始性的运输。 *)

Definition initial_iso {X Y : C} (HX : is_initial X) (i : X ≅ Y)
  : is_initial Y.
Proof.
  apply (@terminal_iso (C^op) X Y HX).
  exists i.2.1, i.1. split.
  - exact (fst i.2.2).
  - exact (snd i.2.2).
Defined.

(** Arrows out of an initial object agree at every target. *)

(** 从始对象到同一目标的态射相等。 *)

Lemma initial_arrow_eq {X Y : C}
    (HX : is_initial X) (f g : Hom X Y)
  : f ≈ g.
Proof. exact (@terminal_arrow_eq (C^op) Y X HX f g). Qed.

Context `{HI : !HasInitial C}.

(** The object selected by the initial-object structure. *)

(** 始对象结构选出的对象。 *)

Definition Init
  : @Ob C
  := @Term (C^op) (@hasOpTerminal C HI).

(** The universal arrow from the selected initial object. *)

(** 从选定始对象出发的泛箭头。 *)

Definition init {X : C}
  : (@Hom C) Init X
  := @term (C^op) (@hasOpTerminal C HI) X.

(** The selected initial object satisfies its universal property. *)

(** 选定始对象满足其泛性质。 *)

Definition initial_universal
  : is_initial Init.
Proof. exact (@terminal_universal (C^op) (@hasOpTerminal C HI)). Defined.

(** Initial-arrow uniqueness is terminal-arrow uniqueness in the opposite
    category. *)

(** 始箭头唯一性就是反范畴中的终箭头唯一性。 *)

Theorem initial_arrow_unique {X : C}
  : is_unique_element (@init X).
Proof. exact (@terminal_arrow_unique (C^op) (@hasOpTerminal C HI) X). Qed.

(** Every arrow from the selected initial object is its universal arrow. *)

(** 从选定始对象出发的任意箭头等于其泛箭头。 *)

Theorem init_η {X : C} (f : Hom Init X)
  : f ≈ init.
Proof. exact (@term_η (C^op) (@hasOpTerminal C HI) X f). Qed.

(** Postcomposition of an initial arrow is the initial arrow. *)

(** 始箭头后合成后仍为始箭头。 *)

Theorem init_comp_r {X Y : C} (f : Hom X Y)
  : f ∘ init ≈ init.
Proof. exact (@term_comp_l (C^op) (@hasOpTerminal C HI) Y X f). Qed.

End Initial.

Notation "0" := Init
  : ob_scope.
Notation "¡" := init
  (at level 0)
  : hom_scope.

(** Any two initial objects are isomorphic by opposite terminal uniqueness. *)

(** 由反范畴中的终对象唯一性，任意两个始对象同构。 *)

Definition initial_unique {C : Cat} {X Y : @Ob C}
    (HX : is_initial X) (HY : is_initial Y)
  : X ≅[C] Y.
Proof.
  pose (i := @terminal_unique (C^op) Y X HY HX).
  exists i.1, i.2.1. split;
    [exact (snd i.2.2) | exact (fst i.2.2)].
Defined.
