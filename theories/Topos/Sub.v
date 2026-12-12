From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Pullback
  Cat.Morphism
  Cat.Subobject.

(** * Sub-object Classifier

<<
   sX ------> s0
    v          v
    |          |
    |          |
    |          |
    v          v
    X ------> SubOC
>>
*)

(** * 子对象分类子

    图中子对象由真值箭头的拉回刻画。 *)

Section SubObjectClassifier.
Context {C : Cat}.

(** The chosen truth arrow universally classifies monomorphisms by pullback
    squares. *)

(** 指定真值箭头通过拉回方形泛地分类单态射。 *)

Definition is_subobject_classifier (Ω : C) (Ω0 : Sub Ω)
  := ∀ A (A0 : Sub A), ∃ χ,
    is_unique (λ χ, ∃ a, is_pullback χ Ω0 A0 A0 a) χ.

(** The domain of a classifier's truth monomorphism is terminal. *)

(** 分类子的真值单态射的定义域是终对象。 *)

Proposition sub_subobject_1 {Ω : C} {Ω0 : Sub Ω}
  : is_subobject_classifier Ω Ω0
    → is_terminal Ω0.
Proof. unfold is_subobject_classifier. intros HSubOC.
  intro A. specialize (HSubOC A id_Sub).
  destruct HSubOC as [χ [[v H1] H2]].
  exists v. split. auto. intros u _.
  destruct H1 as [H1 H3].
  assert (H4 : ∃ a, is_pullback (Ω0 ∘ u) Ω0 A id a).
  { exists u. split. cato. intros. exists q1.
    rewrite comp_assoc in X.
    apply (mor_mono Ω0) in X. split; cato.
    intros h [H4 H5]. rewrite comp_id_l in H4. cato. }
  specialize (H2 (Ω0 ∘ u) H4).
  apply (mor_mono Ω0).
  rewrite H2. rewrite comp_id_r in H1. rewrite H1.
  reflexivity.
Qed.

End SubObjectClassifier.

(** Choose a truth-value object, truth arrow and the full classification
    property relative to the selected terminal component. *)

(** 相对于选定的终对象成分选择真值对象、真箭头及完整分类性质。 *)

Minks.Mixin HasSubObjClassifier {C : Cat}
  extends HasTerminal C
  :=
  { SubOC : C
  ; truth : Hom 1 SubOC
  ; classifier_universal : is_subobject_classifier SubOC (term_Sub truth)
  }.

Arguments HasSubObjClassifier {_} _.
Arguments classifier_universal {_ _ _} _ _.

(** The characteristic arrow of a subobject from the selected classifier. *)

(** 由选定分类子给出的子对象特征箭头。 *)

Definition char {C : Cat} `{HT : !HasTerminal C}
    `{HSC : !HasSubObjClassifier HT} {X Y : C} (m : X ↣ Y)
  : Hom Y SubOC
  := (classifier_universal Y {|sub := X
                             ; sub_mono := m
                             |}).1.

Abbreviation Ω := SubOC.
Abbreviation χ := char.

(** The characteristic arrow is uniquely determined by the classifying
    pullback. *)

(** 特征箭头由分类拉回唯一确定。 *)

Theorem classifier_char_unique {C : Cat} `{HT : !HasTerminal C}
    `{HSC : !HasSubObjClassifier HT} {X Y : C} {m : Mono X Y}
  : is_unique (λ c, is_pullback c truth X m !) (χ m).
Proof.
  destruct (classifier_universal Y {|sub := X
                                   ; sub_mono := m
                                   |}).2
    as [[a [Hcomm Hpb]] Hunique].
  split.
  - split.
    + rewrite <- (term_η a). exact Hcomm.
    + intros Q q1 q2 Hq.
      destruct (Hpb Q q1 q2 Hq) as [h [[H1 H2] Hu]].
      exists h. split.
      * split. exact H1. rewrite <- (term_η a). exact H2.
      * intros k [Hk1 Hk2]. apply Hu. split.
        exact Hk1. rewrite (term_η a). exact Hk2.
  - intros c Hc. apply Hunique. exists !. exact Hc.
Defined.

(** ** Characteristic Arrows and Inverse Images

    Fix only a chosen terminal object and a subobject classifier. Their
    universal properties suffice for equality and pullback laws; no chosen
    pullbacks, products or additional ETCS axioms are needed. *)

(** ** 特征箭头与逆像

    仅固定选定终对象及子对象分类子。其泛性质足以给出相等与拉回律，
    无须选定拉回、积或额外 ETCS 公理。 *)

Section CharacteristicArrows.
Context {C : Cat} `{HT : !HasTerminal C}
    `{HSC : !HasSubObjClassifier HT}.

(** Equivalent representatives of a subobject have equal characteristic
    arrows in the specified hom-set equality. *)

(** 同一子对象的等价表示具有按指定 Hom 相等相等的特征箭头。 *)

Theorem classifier_char_subobject_proper {Y : C} (i j : Sub Y)
    (H : i ~Sub j)
  : χ (sub_mono _ i) ≈ χ (sub_mono _ j).
Proof.
  destruct (classifier_char_unique (m := sub_mono _ i)) as [Hi _].
  destruct (classifier_char_unique (m := sub_mono _ j)) as [_ Hj].
  destruct (pullback_subobject Hi H) as [a HP].
  apply Hj.
  exact (pullback_congr (reflexivity _) (reflexivity _)
    (reflexivity _) (term_η a) HP).
Qed.

(** Changing a monomorphism or its monicity witness within the specified
    arrow equality leaves its characteristic arrow equal. *)

(** 按指定箭头相等改变单态射或其单态性见证，特征箭头仍相等。 *)

Theorem classifier_char_proper {X Y : C} (m n : X ↣ Y) (H : m ≈ n)
  : χ m ≈ χ n.
Proof.
  apply (classifier_char_subobject_proper
    {|sub := X
    ; sub_mono := m
    |}
    {|sub := X
    ; sub_mono := n
    |}).
  split; exists id; simpl; rewrite comp_id_r; [exact H | symmetry; exact H].
Qed.

(** Register respectfulness for rewriting characteristic arrows along
    equality of the underlying monomorphisms. *)

(** 注册保相等性，使特征箭头可沿底层单态射相等重写。 *)

Global Instance char_proper {X Y : C}
  : Proper ((λ (m n : X ↣ Y), m ≈ n) ==> ≈[Y, Ω]) char.
Proof. intros m n H. exact (classifier_char_proper m n H). Qed.

(** Equal characteristic arrows also give mutual factorizations, so they
    detect exactly the specified subobject equivalence. *)

(** 相等的特征箭头也给出相互分解，因此恰好检测指定的子对象等价。 *)

Theorem classifier_char_subobject_eq {Y : C} (i j : Sub Y)
  : i ~Sub j ↔ χ (sub_mono _ i) ≈ χ (sub_mono _ j).
Proof.
  split; [apply classifier_char_subobject_proper | intros H].
  destruct (classifier_char_unique (m := sub_mono _ i)) as [Hi _].
  destruct (classifier_char_unique (m := sub_mono _ j)) as [Hj _].
  split.
  - assert (Hcone : χ (sub_mono _ j) ∘ i ≈ truth ∘ !).
    { rewrite <- H. exact (fst Hi). }
    destruct (snd Hj i i ! Hcone) as [h [[Hh _] _]].
    exists h. symmetry. exact Hh.
  - assert (Hcone : χ (sub_mono _ i) ∘ j ≈ truth ∘ !).
    { rewrite H. exact (fst Hj). }
    destruct (snd Hi j j ! Hcone) as [h [[Hh _] _]].
    exists h. symmetry. exact Hh.
Defined.

(** A pullback of a classified monomorphism is classified by precomposition.
    The square may be supplied without globally choosing pullbacks. *)

(** 分类单态射的拉回由预合成分类；可直接提供方形，无须全局选择拉回。 *)

Theorem classifier_char_pullback {X Y M P : @Ob C}
    (f : Hom X Y) (m : M ↣ Y) (n : P ↣ X) (a : Hom P M)
    (HP : is_pullback f m P n a)
  : χ n ≈ χ m ∘ f.
Proof.
  destruct (classifier_char_unique (m := m)) as [Hm _].
  destruct (classifier_char_unique (m := n)) as [_ Hn].
  symmetry. apply Hn.
  exact (pullback_congr (reflexivity _) (reflexivity _)
    (reflexivity _) (term_η (! ∘ a))
    (pullback_comp Hm HP)).
Qed.

(** The truth subobject is classified by the identity on truth values. *)

(** 真子对象由真值对象上的恒等箭头分类。 *)

Theorem classifier_char_truth
  : χ (Mono_term truth) ≈ id.
Proof.
  destruct (classifier_char_unique (m := Mono_term truth)) as [_ Hu].
  symmetry. apply Hu.
  exact (pullback_congr (reflexivity _) (reflexivity _)
    (reflexivity _) (term_η id) pullback_id).
Qed.

(** The largest subobject has the constantly true characteristic arrow. *)

(** 最大子对象具有恒真的特征箭头。 *)

Theorem classifier_char_top {Y : @Ob C}
  : χ (Mono_id : Y ↣ Y) ≈ truth ∘ !.
Proof.
  destruct (classifier_char_unique (m := (Mono_id : Y ↣ Y)))
    as [_ Hu].
  symmetry. apply Hu. split.
  - rewrite comp_id_r. reflexivity.
  - intros Q q1 q2 Hq. exists q1. split.
    + split.
      * apply comp_id_l.
      * rewrite (term_η (! ∘ q1)), (term_η q2). reflexivity.
    + intros h [Hh _]. rewrite comp_id_l in Hh. exact Hh.
Qed.

End CharacteristicArrows.
