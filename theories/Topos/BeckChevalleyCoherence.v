From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Logic.Natural
  Cat.Terminal
  Cat.Pullback
  Cat.Product.Core
  Cat.Exponential.Core
  Topos.Sub
  Topos.PredicateCategory
  Topos.PredicateReindex
  Topos.ForallAlong
  Topos.Exists
  Topos.BeckChevalley.

(** * Coherent Base-Change Paths

    Paste actual comparison transformations, with the selected reindexing
    boundaries and functor associators. Quantifier Beck–Chevalley then
    respects horizontal pasting and identity squares in [NatEq]. Supplied
    outer squares may carry independent universal witnesses. *)

(** * 相干的基变换路径

    用选定重索引边界及函子结合比较拼接实际比较变换。
    量词 Beck–Chevalley 因而按 [NatEq] 保持水平拼接与恒等方形。
    给定外方形可携带独立的泛性质见证。 *)

(** ** Paths for Arbitrary Predicate Functors

    Only terminal, classifier and pullback choices are needed. The
    functors and comparison transformations are supplied; no quantifier
    formula or universal property is rebuilt here. *)

(** ** 任意谓词函子的路径

    仅需终对象、分类子及拉回选择。函子与比较变换均为给定数据，
    此处不重建量词公式或泛性质。 *)

Section PredicateSquarePaths.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}.

(** Normalize a two-square path to the composite base arrows. The seven
    factors retain both comparisons and all reindexing boundaries. *)

(** 将双方形路径正规化到复合基底箭头；七个因子保留两个比较及全部重索引边界。 *)

Definition PredicateBCPasteN {X Y Z P W Q : C}
    {k : Hom Z Y} {l : Hom W Z} {u : Hom P X} {a : Hom Q P}
    (F : Fct (PredicateCat X) (PredicateCat Y))
    (G : Fct (PredicateCat P) (PredicateCat Z))
    (J : Fct (PredicateCat Q) (PredicateCat W))
    (α : PredicateReindexF k ∘F F ⇒ G ∘F PredicateReindexF u)
    (β : PredicateReindexF l ∘F G ⇒ J ∘F PredicateReindexF a)
  : PredicateReindexF (k ∘ l) ∘F F
    ⇒ J ∘F PredicateReindexF (u ∘ a)
  := (J ∘Nl (PredicateReindexCompIso a u).1)
      ∘Nv (CompF_assoc J (PredicateReindexF a) (PredicateReindexF u)).1
      ∘Nv (β ∘Nr PredicateReindexF u)
      ∘Nv InvN (CompF_assoc (PredicateReindexF l) G (PredicateReindexF u)).1
        (CompF_assoc (PredicateReindexF l) G (PredicateReindexF u)).2
      ∘Nv (PredicateReindexF l ∘Nl α)
      ∘Nv (CompF_assoc (PredicateReindexF l) (PredicateReindexF k) F).1
      ∘Nv (InvN (PredicateReindexCompIso l k).1
        (PredicateReindexCompIso l k).2 ∘Nr F).

(** Reverse the same boundaries around the supplied reverse comparisons;
    the resulting factors need not be native inverses. *)

(** 围绕给定反向比较反转同一组边界；所得因子不要求为原生意义下的逆。 *)

Definition PredicateBCPasteInvN {X Y Z P W Q : C}
    {k : Hom Z Y} {l : Hom W Z} {u : Hom P X} {a : Hom Q P}
    (F : Fct (PredicateCat X) (PredicateCat Y))
    (G : Fct (PredicateCat P) (PredicateCat Z))
    (J : Fct (PredicateCat Q) (PredicateCat W))
    (α : G ∘F PredicateReindexF u ⇒ PredicateReindexF k ∘F F)
    (β : J ∘F PredicateReindexF a ⇒ PredicateReindexF l ∘F G)
  : J ∘F PredicateReindexF (u ∘ a)
    ⇒ PredicateReindexF (k ∘ l) ∘F F
  := ((PredicateReindexCompIso l k).1 ∘Nr F)
      ∘Nv InvN (CompF_assoc (PredicateReindexF l) (PredicateReindexF k) F).1
        (CompF_assoc (PredicateReindexF l) (PredicateReindexF k) F).2
      ∘Nv (PredicateReindexF l ∘Nl α)
      ∘Nv (CompF_assoc (PredicateReindexF l) G (PredicateReindexF u)).1
      ∘Nv (β ∘Nr PredicateReindexF u)
      ∘Nv InvN (CompF_assoc J (PredicateReindexF a) (PredicateReindexF u)).1
        (CompF_assoc J (PredicateReindexF a) (PredicateReindexF u)).2
      ∘Nv (J ∘Nl InvN (PredicateReindexCompIso a u).1
        (PredicateReindexCompIso a u).2).

(** Normalize an identity square using both reindexing unit comparisons
    and the ordinary functor unitors. *)

(** 用两端重索引单位比较与普通函子单位比较正规化恒等方形。 *)

Definition PredicateBCUnitN {X Y : C}
    (F : Fct (PredicateCat X) (PredicateCat Y))
    (α : PredicateReindexF id[Y] ∘F F ⇒ F ∘F PredicateReindexF id[X])
  : F ⇒ F
  := (CompF_id_r F).1
      ∘Nv (F ∘Nl (PredicateReindexIdIso X).1)
      ∘Nv α
      ∘Nv (InvN (PredicateReindexIdIso Y).1
        (PredicateReindexIdIso Y).2 ∘Nr F)
      ∘Nv InvN (CompF_id_l F).1 (CompF_id_l F).2.

(** Both square comparisons can be rewritten before pasting. *)

(** 拼接前可按指定相等改写两个方形比较。 *)

Global Instance predicate_bc_paste_proper {X Y Z P W Q : C}
    {k : Hom Z Y} {l : Hom W Z} {u : Hom P X} {a : Hom Q P}
    (F : Fct (PredicateCat X) (PredicateCat Y))
    (G : Fct (PredicateCat P) (PredicateCat Z))
    (J : Fct (PredicateCat Q) (PredicateCat W))
  : Proper (NatEq ==> NatEq ==> NatEq)
      (@PredicateBCPasteN X Y Z P W Q k l u a F G J).
Proof. intros α α' Eα β β' Eβ. apply preorder_nat_eq. Qed.

(** Three comparisons can be pasted in either order. The outer base
    associativity transports are part of the second path. *)

(** 三个比较可按任一顺序拼接；第二条路径包含外侧基底结合律运输。 *)

Theorem predicate_bc_paste_association {X Y Z P W Q V R : C}
    {k : Hom Z Y} {l : Hom W Z} {m : Hom V W}
    {u : Hom P X} {a : Hom Q P} {c : Hom R Q}
    (F : Fct (PredicateCat X) (PredicateCat Y))
    (G : Fct (PredicateCat P) (PredicateCat Z))
    (J : Fct (PredicateCat Q) (PredicateCat W))
    (M : Fct (PredicateCat R) (PredicateCat V))
    (α : PredicateReindexF k ∘F F ⇒ G ∘F PredicateReindexF u)
    (β : PredicateReindexF l ∘F G ⇒ J ∘F PredicateReindexF a)
    (γ : PredicateReindexF m ∘F J ⇒ M ∘F PredicateReindexF c)
  : PredicateBCPasteN F J M (PredicateBCPasteN F G J α β) γ
    ≈N ((M ∘Nl InvN (PredicateReindexEqIso (comp_assoc u a c)).1
          (PredicateReindexEqIso (comp_assoc u a c)).2)
      ∘Nv PredicateBCPasteN F G M α (PredicateBCPasteN G J M β γ)
      ∘Nv ((PredicateReindexEqIso (comp_assoc k l m)).1 ∘Nr F)).
Proof. apply preorder_nat_eq. Qed.

End PredicateSquarePaths.

(** ** Quantifier Squares

    Add products and their relative exponentials. A first square lies
    over [k], a second over [l], and an independently supplied outer
    square lies over [k ∘ l]. All comparisons retain their own witnesses. *)

(** ** 量词方形

    增加积及其相对指数。第一个方形位于 [k] 之上，第二个位于 [l] 之上，
    独立给定的外方形位于 [k ∘ l] 之上；各比较均保留自己的见证。 *)

Section QuantifierSquareCoherence.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {X Y Z P W Q : C}
  {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
  {l : Hom W Z} {a : Hom Q P} {b : Hom Q W}
  (H : is_pullback f k P u v) (K : is_pullback v l Q a b).

(** Paste the actual forward universal comparisons. *)

(** 拼接实际全称正向比较。 *)

Definition PredicateForallBCPasteN
  : PredicateReindexF (k ∘ l) ∘F PredicateForallAlongF f
    ⇒ PredicateForallAlongF b ∘F PredicateReindexF (u ∘ a)
  := PredicateBCPasteN (PredicateForallAlongF f) (PredicateForallAlongF v)
      (PredicateForallAlongF b) (PredicateForallBCIso H).1
      (PredicateForallBCIso K).1.

(** Paste the actual inverse universal comparisons in the reverse order. *)

(** 按反序拼接实际全称逆比较。 *)

Definition PredicateForallBCPasteInvN
  : PredicateForallAlongF b ∘F PredicateReindexF (u ∘ a)
    ⇒ PredicateReindexF (k ∘ l) ∘F PredicateForallAlongF f
  := PredicateBCPasteInvN (PredicateForallAlongF f) (PredicateForallAlongF v)
      (PredicateForallAlongF b)
      (InvN (PredicateForallBCIso H).1 (PredicateForallBCIso H).2)
      (InvN (PredicateForallBCIso K).1 (PredicateForallBCIso K).2).

(** The existential path uses its own transposed comparison factors. *)

(** 存在路径使用自身转置得到的比较因子。 *)

Definition PredicateExistsBCPasteN
  : PredicateReindexF (k ∘ l) ∘F PredicateExistsF f
    ⇒ PredicateExistsF b ∘F PredicateReindexF (u ∘ a)
  := PredicateBCPasteN (PredicateExistsF f) (PredicateExistsF v)
      (PredicateExistsF b) (PredicateExistsBCIso H).1
      (PredicateExistsBCIso K).1.

(** Its reverse path retains the inverse transposed factors. *)

(** 其反向路径保留逆向转置因子。 *)

Definition PredicateExistsBCPasteInvN
  : PredicateExistsF b ∘F PredicateReindexF (u ∘ a)
    ⇒ PredicateReindexF (k ∘ l) ∘F PredicateExistsF f
  := PredicateBCPasteInvN (PredicateExistsF f) (PredicateExistsF v)
      (PredicateExistsF b)
      (InvN (PredicateExistsBCIso H).1 (PredicateExistsBCIso H).2)
      (InvN (PredicateExistsBCIso K).1 (PredicateExistsBCIso K).2).

(** The pasted universal isomorphism stores the explicit reverse path. *)

(** 拼接全称同构保存显式反向路径。 *)

Definition PredicateForallBCPasteIso
  : PredicateReindexF (k ∘ l) ∘F PredicateForallAlongF f
    ≅N PredicateForallAlongF b ∘F PredicateReindexF (u ∘ a).
Proof.
  exists PredicateForallBCPasteN. intros q.
  exists (PredicateForallBCPasteInvN q). split; exact tt.
Defined.

(** The pasted existential isomorphism likewise stores its reverse path. *)

(** 拼接存在同构同样保存自身反向路径。 *)

Definition PredicateExistsBCPasteIso
  : PredicateReindexF (k ∘ l) ∘F PredicateExistsF f
    ≅N PredicateExistsF b ∘F PredicateReindexF (u ∘ a).
Proof.
  exists PredicateExistsBCPasteN. intros q.
  exists (PredicateExistsBCPasteInvN q). split; exact tt.
Defined.

(** General inversion reads the stored universal reverse components. *)

(** 一般取逆读取所存全称反向分量。 *)

Definition predicate_forall_bc_paste_inv_data (q : Hom X Ω)
  : InvN PredicateForallBCPasteIso.1 PredicateForallBCPasteIso.2 q
    = PredicateForallBCPasteInvN q
  := eq_refl.

(** General inversion also reads the stored existential reverse components. *)

(** 一般取逆也读取所存存在反向分量。 *)

Definition predicate_exists_bc_paste_inv_data (q : Hom X Ω)
  : InvN PredicateExistsBCPasteIso.1 PredicateExistsBCPasteIso.2 q
    = PredicateExistsBCPasteInvN q
  := eq_refl.

Context (L : is_pullback f (k ∘ l) Q (u ∘ a) b).

(** Direct and pasted universal comparisons agree in natural equality. *)

(** 直接与拼接的全称比较按自然相等一致。 *)

Theorem predicate_forall_bc_pasting
  : PredicateForallBCPasteN ≈N (PredicateForallBCIso L).1.
Proof. apply preorder_nat_eq. Qed.

(** The reverse universal paths agree in the same specified equality. *)

(** 反向全称路径按同一指定相等一致。 *)

Theorem predicate_forall_bc_pasting_inv
  : PredicateForallBCPasteInvN
    ≈N InvN (PredicateForallBCIso L).1 (PredicateForallBCIso L).2.
Proof. apply preorder_nat_eq. Qed.

(** Direct and pasted existential comparisons agree naturally. *)

(** 直接与拼接的存在比较自然相等。 *)

Theorem predicate_exists_bc_pasting
  : PredicateExistsBCPasteN ≈N (PredicateExistsBCIso L).1.
Proof. apply preorder_nat_eq. Qed.

(** The inverse existential paths agree without identifying their factors. *)

(** 逆向存在路径相等，而不识别其因子。 *)

Theorem predicate_exists_bc_pasting_inv
  : PredicateExistsBCPasteInvN
    ≈N InvN (PredicateExistsBCIso L).1 (PredicateExistsBCIso L).2.
Proof. apply preorder_nat_eq. Qed.

End QuantifierSquareCoherence.

(** ** Identity Squares

    Supply an identity-base pullback witness for a fixed arrow. Normalize
    its actual comparison through both unit boundaries; neither the
    witness nor its comparison factors must be native identities. *)

(** ** 恒等方形

    为固定箭头给定恒等基底的拉回见证。经两端单位边界正规化实际比较；
    不要求见证或比较因子为原生恒等。 *)

Section QuantifierSquareUnits.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {X Y : C} {f : Hom X Y}
  (H : is_pullback f id[Y] X id[X] f).

(** The normalized universal identity square is the identity in [NatEq]. *)

(** 正规化全称恒等方形按 [NatEq] 为恒等。 *)

Theorem predicate_forall_bc_unit
  : PredicateBCUnitN (PredicateForallAlongF f) (PredicateForallBCIso H).1
    ≈N IdN.
Proof. apply preorder_nat_eq. Qed.

(** The normalized existential identity square satisfies the same unit law. *)

(** 正规化存在恒等方形满足同一单位律。 *)

Theorem predicate_exists_bc_unit
  : PredicateBCUnitN (PredicateExistsF f) (PredicateExistsBCIso H).1
    ≈N IdN.
Proof. apply preorder_nat_eq. Qed.

End QuantifierSquareUnits.
