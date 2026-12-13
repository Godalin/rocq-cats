From Cats Require Export Cat.Diagram.CocycleProduct.

(** * Independent Changes of Product Coefficients

    Restrict the existing product functor's arrow action to the chosen
    endomorphism monoids. This adds no algebra-morphism hierarchy. *)

(** * 积系数的独立变化

    将已有积函子的箭头作用限制到选定自态射幺半群，不添加代数态射层次。 *)

(** ** Product Coefficient Action

    Fix two supplied coefficient functors. Their product reads each
    coordinate separately and retains the original respectful actions. *)

(** ** 积系数作用

    固定两个给定系数函子，其积分别读取每个坐标，保留原保相等作用。 *)

Section ProductAction.
Context {M N M' N' : Monoid} (F : Fct B(M) B(M')) (G : Fct B(N) B(N')).

(** The native action is the existing product functor on endomorphisms. *)

(** 原生作用是已有积函子在自态射上的作用。 *)

Program Definition CocycleProductMapF
  : Fct B(CocycleProductMonoid M N) B(CocycleProductMonoid M' N')
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := @fmap _ _ (F ×F G) (tt, tt) (tt, tt) f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros f g H. exact (@fmap_proper _ _ _ _ (isFct (F ×F G))
    (tt, tt) (tt, tt) f g H).
Qed.
Next Obligation. exact (@fmap_id _ _ _ _ (isFct (F ×F G)) (tt, tt)). Qed.
Next Obligation.
  exact (@fmap_comp _ _ _ _ (isFct (F ×F G)) (tt, tt) (tt, tt) (tt, tt) f g).
Qed.

(** Coefficient change commutes with pairing on every shape. *)

(** 在每个形状上，系数变化与配对交换。 *)

Lemma two_cocycle_product_map_pair {J : Cat} (c : TwoCocycle J M) (d : TwoCocycle J N)
  : TwoCocycleEq (TwoCocycleMap CocycleProductMapF (TwoCocyclePair c d))
      (TwoCocyclePair (TwoCocycleMap F c) (TwoCocycleMap G d)).
Proof. intros x y z f g. split; reflexivity. Qed.

(** First-coordinate projection commutes with the selected action. *)

(** 第一坐标投影与选定作用交换。 *)

Lemma two_cocycle_product_map_fst {J : Cat}
    (c : TwoCocycle J (CocycleProductMonoid M N))
  : TwoCocycleEq
      (TwoCocycleMap (CocycleProductFstF M' N') (TwoCocycleMap CocycleProductMapF c))
      (TwoCocycleMap F (TwoCocycleMap (CocycleProductFstF M N) c)).
Proof. intros x y z f g. reflexivity. Qed.

(** Second-coordinate projection commutes with the selected action. *)

(** 第二坐标投影与选定作用交换。 *)

Lemma two_cocycle_product_map_snd {J : Cat}
    (c : TwoCocycle J (CocycleProductMonoid M N))
  : TwoCocycleEq
      (TwoCocycleMap (CocycleProductSndF M' N') (TwoCocycleMap CocycleProductMapF c))
      (TwoCocycleMap G (TwoCocycleMap (CocycleProductSndF M N) c)).
Proof. intros x y z f g. reflexivity. Qed.

End ProductAction.

(** ** Functorial Coefficient Laws

    Compare coefficient actions, not native functor or preservation records. *)

(** ** 函子性系数定律

    比较系数作用，而非原生函子或保持性记录。 *)

Section ActionLaws.
Context {M N : Monoid}.

(** Two identity actions give the identity coordinate action. *)

(** 两个恒等作用给出恒等坐标作用。 *)

Lemma cocycle_product_map_id (x : CocycleProductMonoid M N)
  : @fmap _ _ (CocycleProductMapF (IdF : Fct B(M) B(M)) (IdF : Fct B(N) B(N)))
      tt tt x ≈S x.
Proof. destruct x. split; reflexivity. Qed.

(** Successive independent changes agree with their component composites. *)

(** 依次独立变化与其分量复合相符。 *)

Lemma cocycle_product_map_comp {M' N' M'' N'' : Monoid}
    (F : Fct B(M) B(M')) (G : Fct B(N) B(N'))
    (F' : Fct B(M') B(M'')) (G' : Fct B(N') B(N''))
    (x : CocycleProductMonoid M N)
  : @fmap _ _ (CocycleProductMapF (F' ∘F F) (G' ∘F G)) tt tt x ≈S
      @fmap _ _ (CocycleProductMapF F' G') tt tt
        (@fmap _ _ (CocycleProductMapF F G) tt tt x).
Proof. destruct x. cbn. destruct (F tt), (G tt). split; reflexivity. Qed.

End ActionLaws.
