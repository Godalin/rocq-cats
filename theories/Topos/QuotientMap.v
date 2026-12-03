From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Subobject
  Topos.Sub
  Topos.EffectiveEquivalence.

(** * Maps between Effective Quotients

    Fix named elementary-topos choices. A map preserving two supplied
    equivalence subobjects is witnessed by an actual factor between their
    relation objects. Descend it through the existing quotient universal
    property; do not choose a new quotient or relation category. *)

(** * 有效商之间的映射

    固定具名初等拓扑斯选择。保留两个给定等价子对象的映射，由其关系对象之间
    的实际因子见证。经已有商泛性质使其下降，不另选商或关系范畴。 *)

Section QuotientMaps.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B : C} (R : Sub (A × A)) (S : Sub (B × B))
  (ER : ∀ Q : C, Equivalence
    (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩))
  (ES : ∀ Q : C, Equivalence
    (λ x y : Hom Q B, is_factored_through S ⟨x, y⟩))
  (f : Hom A B) (F : is_factored_through S ((f × f) ∘ R)).

(** Keep the given relation factor when reading its two projection legs. *)

(** 读取两条投影边时，保留给定关系因子。 *)

Local Definition quotient_relation_factor
  : is_factored_through S ⟨f ∘ (π1 ∘ R), f ∘ (π2 ∘ R)⟩.
Proof.
  destruct F as [r Hr]. exists r.
  transitivity ((f × f) ∘ R).
  - symmetry. rewrite cross_η, product_comp_r, !comp_assoc. reflexivity.
  - exact Hr.
Defined.

(** The target quotient identifies the two related input legs. *)

(** 目标商识别两条相关输入边。 *)

Local Theorem quotient_map_comm
  : (equivalence_quotient S ∘ f) ∘ (π1 ∘ R)
    ≈ (equivalence_quotient S ∘ f) ∘ (π2 ∘ R).
Proof.
  rewrite !comp_assoc.
  exact (fst (equivalence_quotient_relation S ES _ _) quotient_relation_factor).
Qed.

(** Read the mediator in the original category, retaining the existing
    quotient's actual descent rather than its opposite-category view. *)

(** 在原范畴中读取中介，保留已有商的实际下降，而非其反范畴视图。 *)

Definition QuotientMap : Hom (EquivalenceQuotient R) (EquivalenceQuotient S)
  := (snd (equivalence_quotient_universal R ER) (EquivalenceQuotient S)
      (equivalence_quotient S ∘ f) quotient_map_comm).1.

(** The original projection square commutes in specified Hom equality. *)

(** 原投影方形在指定 Hom 相等下交换。 *)

Theorem quotient_map_beta
  : QuotientMap ∘ equivalence_quotient R ≈ equivalence_quotient S ∘ f.
Proof.
  exact (this (snd (equivalence_quotient_universal R ER) (EquivalenceQuotient S)
    (equivalence_quotient S ∘ f) quotient_map_comm).2).
Qed.

(** The projection boundary uniquely determines a quotient map. *)

(** 投影边界唯一确定商映射。 *)

Theorem quotient_map_unique
    (d : Hom (EquivalenceQuotient R) (EquivalenceQuotient S))
    (D : d ∘ equivalence_quotient R ≈ equivalence_quotient S ∘ f)
  : d ≈ QuotientMap.
Proof.
  apply (equivalence_quotient_epi R). rewrite D, quotient_map_beta. reflexivity.
Qed.

End QuotientMaps.

(** ** Identity and Composite Relation Factors

    Only products are needed to transport the actual relation factors.
    These operations impose no equivalence or classifier assumptions. *)

(** ** 恒等及复合关系因子

    仅需积即可传递实际关系因子；这些操作不要求等价律或分类子。 *)

Section RelationFactors.
Context {C : Cat} `{HP : !HasProduct C}.

(** Retain the identity of the original relation object. *)

(** 保留原关系对象上的恒等箭头。 *)

Definition quotient_relation_id {A : C} (R : Sub (A × A))
  : is_factored_through R ((id[A] × id[A]) ∘ R).
Proof. exists id[R]. rewrite cross_id, comp_id_l, comp_id_r. reflexivity. Defined.

(** Regard a supplied subobject factor as preservation by the identity
    base map, keeping that very factor. *)

(** 将给定子对象因子视为恒等基底映射的保持性，保留同一因子。 *)

Definition quotient_relation_sub {A : C} (R S : Sub (A × A)) (F : R ≲Sub S)
  : is_factored_through S ((id[A] × id[A]) ∘ R).
Proof. destruct F as [r Hr]. exists r. rewrite cross_id, comp_id_l. exact Hr. Defined.

(** Compose the supplied relation factors themselves, not freshly reflected
    factors obtained from equality of class predicates. *)

(** 直接复合给定关系因子，而非从类谓词相等重新反映因子。 *)

Definition quotient_relation_comp {A B D : C}
    (R : Sub (A × A)) (S : Sub (B × B)) (T : Sub (D × D))
    (f : Hom A B) (g : Hom B D)
    (F : is_factored_through S ((f × f) ∘ R))
    (G : is_factored_through T ((g × g) ∘ S))
  : is_factored_through T (((g ∘ f) × (g ∘ f)) ∘ R).
Proof.
  destruct F as [r Hr], G as [s Hs]. exists (s ∘ r).
  rewrite cross_comp, comp_assoc, Hr, <- comp_assoc, Hs, comp_assoc.
  reflexivity.
Defined.

End RelationFactors.

(** ** Functorial Laws

    Work with the same chosen components. Epimorphic cancellation compares
    quotient maps by their projection squares, never by equality of the
    relation-law records or the selected relation factors. *)

(** ** 函子律

    使用相同选定成分。满态消去通过投影方形比较商映射，不比较关系律记录
    或所选关系因子的原生相等。 *)

Section QuotientMapLaws.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B D : C} (R : Sub (A × A)) (S : Sub (B × B)) (T : Sub (D × D))
  (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩))
  (ES : ∀ Q : C, Equivalence (λ x y : Hom Q B, is_factored_through S ⟨x, y⟩))
  (ET : ∀ Q : C, Equivalence (λ x y : Hom Q D, is_factored_through T ⟨x, y⟩)).

(** Quotienting the identity gives the identity in Hom equality. *)

(** 恒等映射的商映射在 Hom 相等下为恒等。 *)

Theorem quotient_map_id
  : QuotientMap R R ER ER id[A] (quotient_relation_id R)
    ≈ id[EquivalenceQuotient R].
Proof.
  symmetry. apply quotient_map_unique. rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

(** Specified equality of the base maps suffices; both the equivalence-law
    families and the supplied relation factors may be different. *)

(** 基底映射的指定相等已足够；等价律族及给定关系因子均可以不同。 *)

Theorem quotient_map_congr
    (ER' : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩))
    (ES' : ∀ Q : C, Equivalence (λ x y : Hom Q B, is_factored_through S ⟨x, y⟩))
    (f f' : Hom A B)
    (F : is_factored_through S ((f × f) ∘ R))
    (F' : is_factored_through S ((f' × f') ∘ R)) (H : f ≈ f')
  : QuotientMap R S ER ES f F ≈ QuotientMap R S ER' ES' f' F'.
Proof.
  apply (equivalence_quotient_epi R).
  rewrite !quotient_map_beta, H. reflexivity.
Qed.

(** The composite uses the actual composite relation factor. *)

(** 复合使用实际的复合关系因子。 *)

Theorem quotient_map_comp (f : Hom A B) (g : Hom B D)
    (F : is_factored_through S ((f × f) ∘ R))
    (G : is_factored_through T ((g × g) ∘ S))
  : QuotientMap R T ER ET (g ∘ f) (quotient_relation_comp R S T f g F G)
    ≈ QuotientMap S T ES ET g G ∘ QuotientMap R S ER ES f F.
Proof.
  symmetry. apply quotient_map_unique.
  rewrite comp_assoc, (quotient_map_beta R S ER ES f F), <- comp_assoc,
    (quotient_map_beta S T ES ET g G), comp_assoc. reflexivity.
Qed.

End QuotientMapLaws.

(** ** Specified Inverses and Presentations

    A supplied inverse must also preserve the relations. Keep its quotient
    map as the actual inverse; equivalent subobjects then compare by the
    two identity-base relation factors, without native object equality. *)

(** ** 指定逆与表示

    给定逆也须保持关系。保留其商映射作为实际逆；于是等价子对象可通过两条
    恒等基底关系因子比较，而不要求对象原生相等。 *)

Section QuotientMapInverses.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** The selected base inverse induces the selected quotient inverse.
    Forward preservation alone does not imply inverse preservation. *)

(** 所选基底逆诱导所选商逆；仅有正向保持性并不能推出逆的保持性。 *)

Definition QuotientMapIso {A B : C} (R : Sub (A × A)) (S : Sub (B × B))
    (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩))
    (ES : ∀ Q : C, Equivalence (λ x y : Hom Q B, is_factored_through S ⟨x, y⟩))
    (f : Hom A B) (I : is_iso f)
    (F : is_factored_through S ((f × f) ∘ R))
    (G : is_factored_through R ((I.1 × I.1) ∘ S))
  : is_iso (QuotientMap R S ER ES f F).
Proof.
  exists (QuotientMap S R ES ER I.1 G). split.
  - unfold is_linv_of. transitivity (QuotientMap R R ER ER (I.1 ∘ f)
      (quotient_relation_comp R S R f I.1 F G)).
    + symmetry. apply quotient_map_comp.
    + transitivity (QuotientMap R R ER ER id (quotient_relation_id R)).
      * apply quotient_map_congr. exact (fst I.2).
      * apply quotient_map_id.
  - unfold is_rinv_of. transitivity (QuotientMap S S ES ES (f ∘ I.1)
      (quotient_relation_comp S R S I.1 f G F)).
    + symmetry. apply quotient_map_comp.
    + transitivity (QuotientMap S S ES ES id (quotient_relation_id S)).
      * apply quotient_map_congr. exact (snd I.2).
      * apply quotient_map_id.
Defined.

(** Equivalent presentations give an isomorphism whose two arrows are the
    identity-base quotient maps obtained from the given factors. *)

(** 等价表示给出同构，其两条箭头就是由给定因子得到的恒等基底商映射。 *)

Definition QuotientPresentationIso {A : C} (R S : Sub (A × A))
    (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩))
    (ES : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through S ⟨x, y⟩))
    (H : R ~Sub S)
  : EquivalenceQuotient R ≅[C] EquivalenceQuotient S.
Proof.
  exists (QuotientMap R S ER ES id (quotient_relation_sub R S (fst H))).
  exact (QuotientMapIso R S ER ES id (@iso_refl C A).2
    (quotient_relation_sub R S (fst H)) (quotient_relation_sub S R (snd H))).
Defined.

End QuotientMapInverses.
