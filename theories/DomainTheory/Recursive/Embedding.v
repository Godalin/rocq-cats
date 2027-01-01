From Cats.DomainTheory.DCPO Require Export
  CCC.

#[local]
Open Scope order_scope.

(** * Embeddings and Projections

    An embedding admits a continuous retraction. In the other
    direction the composite approximates the identity from below.
    The two laws imply the order adjunction. *)

(** * 嵌入与投影

    嵌入带有连续的收缩映射。反向复合从下方逼近恒等映射。
    两条定律蕴含序伴随。 *)

Minks.Mixin HasProjection (D E : DCPO) (e : ScottMap D E)
  :=
  { project : ScottMap E D
  ; project_embed (x : D) : project (e x) ≈S x
  ; embed_project (y : E) : e (project y) ≤ y
  }.

Minks.Struct EPPair (D E : DCPO)
  over  embedding : ScottMap D E
  with  hasProjection : HasProjection [D, E, embedding].

Arguments MakeEPPair {_ _} & _ _.

Definition embed {D E : DCPO} (p : EPPair D E)
  : ScottMap D E
  := EPPairToScottMap D E p.

Definition proj {D E : DCPO} (p : EPPair D E)
  : ScottMap E D
  := @project D E _ (EPPair_hasProjection D E p).

Lemma ep_section {D E : DCPO} (p : EPPair D E) (x : D)
  : proj p (embed p x) ≈S x.
Proof. exact (@project_embed _ _ _ (EPPair_hasProjection D E p) x). Qed.

Lemma ep_bound {D E : DCPO} (p : EPPair D E) (y : E)
  : embed p (proj p y) ≤ y.
Proof. exact (@embed_project _ _ _ (EPPair_hasProjection D E p) y). Qed.

Lemma ep_adj {D E : DCPO} (p : EPPair D E) (x : D) (y : E)
  : embed p x ≤ y ↔ x ≤ proj p y.
Proof.
  split; intro h.
  - rewrite <- (ep_section p x).
    exact (scott_mono (f := proj p) _ _ h).
  - transitivity (embed p (proj p y)); [|apply ep_bound].
    exact (scott_mono (f := embed p) _ _ h).
Qed.

(** ** The Endofunction Construction

    Precomposition uses the projection and postcomposition
    the embedding. Interchanging them gives the retraction.
    This is how the negative occurrence of the argument acts. *)

(** ** 自映射域构造

    预复合使用投影，后复合使用嵌入。对调二者给出收缩映射。
    这里自变量的负出现通过投影起作用。 *)

Definition ScottAt {D E : DCPO} (x : D)
  : ScottMap (ScottExp D E) E
  := ScottComp ScottEval (ScottPair (ScottId _) (ScottConst x)).

Definition ScottWhisker {D E F G : DCPO}
    (q : ScottMap F G) (p : ScottMap D E)
  : ScottMap (ScottExp E F) (ScottExp D G).
Proof.
  refine (ScottLambda (F := ScottExp E F)
    (λ f, ScottComp q (ScottComp f p)) _).
  intro x. exact (ScottMap_isScott _ _
    (ScottComp q (ScottAt (E := F) (p x)))).
Defined.

Definition EndEP {D E : DCPO} (p : EPPair D E)
  : EPPair (ScottExp D D) (ScottExp E E).
Proof.
  refine (MakeEPPair (ScottWhisker (embed p) (proj p)) _).
  refine {|project := ScottWhisker (proj p) (embed p)
          ; project_embed := _
          ; embed_project := _|}.
  - intro f.
    apply ScottExp_ext. intro x.
    change (proj p (embed p (f (proj p (embed p x)))) ≈S f x).
    rewrite !ep_section. reflexivity.
  - intros g y.
    refine (leq_trans _ _ _ (ep_bound p _) _).
    exact (scott_mono (f := g) _ _ (ep_bound p y)).
Defined.

(** Constant functions and evaluation at bottom start the tower. *)

(** 常值函数与在底元处求值给出塔的第一步。 *)

Definition ConstantEP (D : DCPO) `{!HasBottom D}
  : EPPair D (ScottExp D D).
Proof.
  refine (MakeEPPair (ScottLambda (λ x, ScottConst x)
    (λ _, ScottMap_isScott _ _ (ScottId D))) _).
  refine {|project := ScottAt ⊥
          ; project_embed := _
          ; embed_project := _|}.
  - intro x. reflexivity.
  - intros f x. exact (scott_mono (f := f) _ _ (bottom_leq x)).
Defined.
