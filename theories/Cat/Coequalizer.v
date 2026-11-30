From Cats Require Import
  Cat.Core
  Cat.Equalizer.

(** * Coequalizers *)

(** * 余等化子 *)

(** A candidate coequalizer is an equalizer in the opposite category. *)

(** 候选余等化子就是反范畴中的等化子。 *)

Definition is_coequalizer {C : Cat} {X Y : C}
    (f g : Hom X Y) (Q : C) (q : Hom Y Q)
  := is_equalizer (C := C^op) f g Q q.

Notation "q '⦂' 'Coeq(' f ',' g ')'"
  := (is_coequalizer f g _ q)
  (at level 1, no associativity)
  : cat_scope.

(** Store only the chosen equalizers of the opposite category. *)

(** 只存储反范畴的选定等化子。 *)

Minks.Mixin HasCoequalizer (C : Cat)
  :=
  { hasOpEqualizer :: HasEqualizer (C^op)
  }.

(** Fix a category with chosen coequalizers. The opposite equalizer gives the
    projection and the factor of each coequalizing arrow. *)

(** 固定具有选定余等化子的范畴。从反范畴的等化子得到投影及余等化箭头的分解。 *)

Section ChosenCoequalizer.
Context {C : Cat} `{HC : !HasCoequalizer C}.
Context {X Y : C}.

(** The selected coequalizer object is its opposite equalizer object. *)

(** 选定余等化子对象就是反范畴中的等化子对象。 *)

Definition CoeqObj (f g : Hom X Y)
  : C
  := EqObj (C := C^op) f g.

(** The coequalizer projection is the opposite equalizer inclusion. *)

(** 余等化子投影就是反范畴中的等化子包含箭头。 *)

Definition coeqπ (f g : Hom X Y)
  : Hom Y (CoeqObj f g)
  := eqι (C := C^op) f g.

(** The full universal property is inherited without additional data. *)

(** 完整泛性质直接继承，不增加数据。 *)

Definition coequalizer_universal {f g : Hom X Y}
  : (coeqπ f g) ⦂ Coeq(f,g)
  := equalizer_universal (C := C^op) (f := f) (g := g).

(** Factor a coequalizing arrow using the original equalizer mediator. *)

(** 使用原等化子中介分解余等化箭头。 *)

Definition coequalize {Q : C} {f g : Hom X Y} (q : Hom Y Q)
    (H : q ∘ f ≈ q ∘ g)
  : Hom (CoeqObj f g) Q
  := equalize (C := C^op) q H.

End ChosenCoequalizer.

Notation "'Coeq[' f ',' g ']'"
  := (CoeqObj f g)
  (at level 0, format "Coeq[ f , g ]")
  : ob_scope.
Notation "'πcoeq[' f ',' g ']'"
  := (coeqπ f g)
  (at level 0, format "πcoeq[ f , g ]")
  : hom_scope.
Notation "'coeq⟨' q ',' H '⟩'"
  := (coequalize q H)
  (at level 0, format "coeq⟨ q , H ⟩")
  : hom_scope.

(** ** Laws of Chosen Coequalizers

    Assume chosen coequalizers in [C]. Derive the mediator equations,
    uniqueness and composition laws from the equalizer theory on the opposite
    category. *)

(** ** 选定余等化子的定律

    假定 [C] 具有选定余等化子，由反范畴上的等化子理论导出中介方程、唯一性及复合定律。 *)

Section CoequalizerLaws.
Context {C : Cat} `{HC : !HasCoequalizer C}.

(** The chosen projection coequalizes the pair. *)

(** 选定投影余等化给定平行箭头对。 *)

Theorem coequalizer_comm {X Y : C} {f g : Hom X Y}
  : πcoeq[f,g] ∘ f ≈ πcoeq[f,g] ∘ g.
Proof.
  exact (equalizer_comm (C := C^op) (f := f) (g := g)).
Qed.

(** The factor is unique with its specified projection composite. *)

(** 分解由其与投影的指定复合唯一确定。 *)

Theorem coequalizer_mediator_unique {X Y Q : C}
    {f g : Hom X Y}
    (q : Hom Y Q) (H : q ∘ f ≈ q ∘ g)
  : is_unique (λ h, h ∘ πcoeq[f,g] ≈ q) coeq⟨q,H⟩.
Proof.
  exact (equalizer_mediator_unique (C := C^op) q H).
Qed.

(** Factoring and composing with the projection recovers the arrow. *)

(** 分解后与投影复合恢复原箭头。 *)

Theorem coequalizer_β {X Y Q : C} {f g : Hom X Y}
    (q : Hom Y Q) (H : q ∘ f ≈ q ∘ g)
  : coeq⟨q,H⟩ ∘ πcoeq[f,g] ≈ q.
Proof. exact (equalizer_β (C := C^op) q H). Qed.

(** Respectfulness does not compare the commutativity witnesses. *)

(** 保相等性不比较交换性见证。 *)

Theorem coequalizer_proper {X Y Q : C}
    {f g : Hom X Y} {q q' : Hom Y Q}
    (H : q ∘ f ≈ q ∘ g) (H' : q' ∘ f ≈ q' ∘ g)
    (Hq : q ≈ q')
  : coeq⟨q,H⟩ ≈ coeq⟨q',H'⟩.
Proof.
  exact (equalizer_proper (C := C^op) H H' Hq).
Qed.

(** Factoring commutes with postcomposition. *)

(** 分解与后合成交换。 *)

Theorem coequalizer_comp {X Y Q R}
    {f g : Hom X Y} (q : Hom Y Q)
    (H : q ∘ f ≈ q ∘ g) (k : Hom Q R)
    (Hk : (k ∘ q) ∘ f ≈ (k ∘ q) ∘ g)
  : coeq⟨k ∘ q,Hk⟩ ≈ k ∘ coeq⟨q,H⟩.
Proof.
  exact (equalizer_comp (C := C^op) q H k Hk).
Qed.

(** Factoring a projection composite recovers its original factor. *)

(** 分解投影复合后恢复原分解。 *)

Theorem coequalizer_η {X Y Q : C} {f g : Hom X Y}
    (h : Hom Coeq[f,g] Q)
    (H : (h ∘ πcoeq[f,g]) ∘ f ≈ (h ∘ πcoeq[f,g]) ∘ g)
  : coeq⟨h ∘ πcoeq[f,g],H⟩ ≈ h.
Proof. exact (equalizer_η (C := C^op) h H). Qed.

End CoequalizerLaws.

(** Cancellation follows directly from opposite equalizer cancellation. *)

(** 消去律直接来自反范畴中等化子的消去律。 *)

Theorem coequalizer_hom_ext {C : Cat}
    {X Y E Q : C} {f g : Hom X Y}
    {e : Hom Y E} (HE : e ⦂ Coeq(f,g)) (u v : Hom E Q)
    (H : u ∘ e ≈ v ∘ e)
  : u ≈ v.
Proof.
  exact (equalizer_hom_ext (C := C^op) HE u v H).
Qed.
