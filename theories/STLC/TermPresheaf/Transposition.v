From Cats Require Import
  STLC.TermPresheaf.Binary
  STLC.TermPresheaf.FunctionMap
  STLC.TermPresheaf.Curry
  STLC.TermPresheaf.Core
  STLC.TermPresheaf.Embedding
  STLC.Types.Category
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Functor.
From Cats.Set.Category Require Import
  Core
  Product.

#[local]
Existing Instances TyCat_HasProduct TyCat_HasExponential.

(** * Transposition and Substitution *)

(** * 转置与代换 *)

Section TermPresheafTransposition.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.

(** ** Parameter, argument and result changes

    Keep the existing binary action and selected transposes. Their common
    application equation identifies the two curry routes by the accepted
    uniqueness. Original source exponential laws give the same square for
    actual recovered substitutions. No semantic action or new universal
    property is introduced. *)

(** ** 参数、输入与结果的变换

    保留已有二元作用及选定转置。共同应用方程通过已接收唯一性比较两条
    柯里化路径。原源指数律为实际恢复代换给出同一方形。不引入语义作用或
    新泛性质。 *)

Section TermCurrySubstitution.

(** Changing all three maps before currying agrees with the original
    function action after currying and parameter substitution. *)

(** 柯里化前改变三个映射，与柯里化后作原函数作用及参数代换相等。 *)

Lemma term_curry_binary_change (Z A U Y D V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
  : TermRepresentableCurryN Y D V (TermBinaryChangeN Z A U Y D V α p q r) ≈N
      ((TermFunctionMapN A D U V q r ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p).
Proof.
  symmetry. refine (term_representable_curry_unique Y D V
    (TermBinaryChangeN Z A U Y D V α p q r)
    ((TermFunctionMapN A D U V q r ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p) _).
  intros Γ [y d]. exact (tm_eq_trans
    (term_function_map_β A D U V q r (TermRepresentableCurryN Z A U α Γ (p Γ y)) d)
    (func_proper (r Γ) _ _ (term_representable_curry_β Z A U α (p Γ y) (q Γ d)))).
Qed.

(** The actual source transpose satisfies the same square using its
    original context and exponential-action laws. *)

(** 实际源转置通过原上下文及指数作用律满足同一方形。 *)

Lemma term_curry_binary_sub (Z A U Y D V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
  : @curry T _ _ D V Y
      (TermBinarySub Y D V (TermBinaryChangeN Z A U Y D V α p q r)) ≈
      @exp_dimap T _ _ A D U V
        (term_syntax_preimage q) (term_syntax_preimage r) ∘
      @curry T _ _ A U Z (TermBinarySub Z A U α) ∘
      term_syntax_preimage p.
Proof.
  rewrite (term_binary_sub_change Z A U Y D V α p q r).
  pose (p0 := (term_syntax_preimage p : @Hom T Y Z)).
  pose (q0 := (term_syntax_preimage q : @Hom T D A)).
  pose (r0 := (term_syntax_preimage r : @Hom T U V)).
  pose (σ := TermBinarySub Z A U α).
  pose proof (@cross_comp T _ Y D Z D Z A id q0 p0 id) as K.
  rewrite comp_id_l, comp_id_r in K.
  transitivity (@curry T _ _ D V Y
    ((r0 ∘ σ ∘ (@cross T (TyCat_HasProduct B) Z D Z A id q0)) ∘
      (@cross T _ Y D Z D p0 id))).
  - apply exp_curry_proper. rewrite !comp_assoc, <- K. reflexivity.
  - rewrite (@exp_curry_comp_r T (TyCat_HasProduct B) _ D V Z Y
      (r0 ∘ σ ∘ (@cross T (TyCat_HasProduct B) Z D Z A id q0)) p0).
    rewrite (@exp_curry_dimap T (TyCat_HasProduct B) _ A D U V Z q0 r0 σ).
    reflexivity.
Qed.

(** Successive changes retain the displayed nested function-map path. *)

(** 相继换元保留所示嵌套函数映射路径。 *)

Lemma term_curry_binary_comp (Z A U Y D V X E W : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
    (s : P X ⇒ P Y) (t : P E ⇒ P D) (v : P V ⇒ P W)
  : TermRepresentableCurryN X E W
      (TermBinaryChangeN Y D V X E W (TermBinaryChangeN Z A U Y D V α p q r) s t v) ≈N
      ((TermFunctionMapN D E V W t v ∘Nv
        ((TermFunctionMapN A D U V q r ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p)) ∘Nv s).
Proof.
  transitivity ((TermFunctionMapN D E V W t v ∘Nv
    TermRepresentableCurryN Y D V (TermBinaryChangeN Z A U Y D V α p q r)) ∘Nv s).
  - exact (term_curry_binary_change Y D V X E W (TermBinaryChangeN Z A U Y D V α p q r) s t v).
  - apply nat_comp_proper; [|reflexivity].
    apply nat_comp_proper; [reflexivity | exact (term_curry_binary_change Z A U Y D V α p q r)].
Qed.

(** Undoing a given change before curry recovers the original transpose. *)

(** 柯里化前撤销给定换元，恢复原转置。 *)

Lemma term_curry_binary_inverse_l (Z A U Y D V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ≅N P Z) (q : P D ≅N P A) (r : P U ≅N P V)
  : TermRepresentableCurryN Z A U
      (TermBinaryChangeN Y D V Z A U (TermBinaryChangeN Z A U Y D V α p.1 q.1 r.1)
        (InvN p.1 p.2) (InvN q.1 q.2) (InvN r.1 r.2)) ≈N TermRepresentableCurryN Z A U α.
Proof. apply term_representable_curry_proper. exact (term_binary_change_inverse_l Z A U Y D V α p q r). Qed.

(** The opposite selected inverse path also transports through curry. *)

(** 相反的选定逆路径也通过柯里化运输。 *)

Lemma term_curry_binary_inverse_r (Z A U Y D V : Ty B)
    (β : PointwiseProductF (P Y) (P D) ⇒ P V)
    (p : P Y ≅N P Z) (q : P D ≅N P A) (r : P U ≅N P V)
  : TermRepresentableCurryN Y D V
      (TermBinaryChangeN Z A U Y D V
        (TermBinaryChangeN Y D V Z A U β (InvN p.1 p.2) (InvN q.1 q.2) (InvN r.1 r.2))
        p.1 q.1 r.1) ≈N TermRepresentableCurryN Y D V β.
Proof. apply term_representable_curry_proper. exact (term_binary_change_inverse_r Z A U Y D V β p q r). Qed.

End TermCurrySubstitution.

(** ** The same selected curry with its actual inverse

    Only syntax term presheaves are parameters. Both natural Hom setoids
    belong to the same existing functor category; no source substitution
    Hom is forced into this common native size. Beta and the accepted
    uniqueness give both paths without rebuilding a universal property. *)

(** ** 同一选定柯里化及其实际逆

    参数仅为语法项预层。两个自然 Hom 广集属于同一已有函子范畴，不将源
    代换 Hom 强制放入此共同原生大小。β 及已接收唯一性给出两条路径，
    不重新建立泛性质。 *)

Section TermTransposition.
Let N := FctCat (C^op) SetCat@{b e _ l}.

(** Uncurry by original application, retaining the supplied natural map. *)

(** 由原应用反柯里化，保留所给自然映射。 *)

Definition TermUncurryN (Z A U : Ty B) (k : P Z ⇒ P (ty_arr A U))
  : PointwiseProductF (P Z) (P A) ⇒ P U
  := TermApplicationN A U ∘Nv PointwiseProductN k IdN.

(** Respectfulness follows from application congruence. *)

(** 保相等性来自应用同余。 *)

Global Instance term_uncurry_proper (Z A U : Ty B)
  : Proper (NatEq ==> NatEq) (TermUncurryN Z A U).
Proof. intros k j H Γ [z a]. exact (tm_eq_app (H Γ z) (tm_eq_refl a)). Qed.

(** The first path is the already accepted selected curry beta law. *)

(** 第一条路径为已接收选定柯里化 β 律。 *)

Lemma term_uncurry_curry (Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
  : TermUncurryN Z A U (TermRepresentableCurryN Z A U α) ≈N α.
Proof. exact (term_representable_curry_nat_β Z A U α). Qed.

(** The second path uses the existing uniqueness at the supplied map. *)

(** 第二条路径在所给映射处使用已有唯一性。 *)

Lemma term_curry_uncurry (Z A U : Ty B) (k : P Z ⇒ P (ty_arr A U))
  : TermRepresentableCurryN Z A U (TermUncurryN Z A U k) ≈N k.
Proof.
  symmetry. exact (term_representable_curry_unique Z A U (TermUncurryN Z A U k) k (reflexivity _)).
Qed.

(** Package the original curry as a respectful map of natural Hom setoids. *)

(** 将原柯里化打包为自然 Hom 广集之间的保相等映射。 *)

Program Definition TermCurryResp (Z A U : Ty B)
  : @HomSet N (PointwiseProductF (P Z) (P A)) (P U) →r
      @HomSet N (P Z) (P (ty_arr A U))
  := MakeFunS_resp
    {|resp_func := TermRepresentableCurryN Z A U
    ; resp_proper := term_representable_curry_proper Z A U
    |}.

(** Package the actual application-based inverse, without changing its data. *)

(** 打包基于实际应用的逆，不改变其数据。 *)

Program Definition TermUncurryResp (Z A U : Ty B)
  : @HomSet N (P Z) (P (ty_arr A U)) →r
      @HomSet N (PointwiseProductF (P Z) (P A)) (P U)
  := MakeFunS_resp
    {|resp_func := TermUncurryN Z A U
    ; resp_proper := term_uncurry_proper Z A U
    |}.

(** The native natural-Hom comparison stores precisely these two operations. *)

(** 原生自然 Hom 比较恰存储这两个运算。 *)

Definition TermCurryHomIso (Z A U : Ty B)
  : @HomSet N (PointwiseProductF (P Z) (P A)) (P U) ≅[SetCat]
      @HomSet N (P Z) (P (ty_arr A U)).
Proof.
  exists (TermCurryResp Z A U), (TermUncurryResp Z A U). split.
  - exact (term_uncurry_curry Z A U).
  - exact (term_curry_uncurry Z A U).
Defined.

(** The inverse direction is natural in all three original syntax changes. *)

(** 逆方向对于三种原语法换元自然。 *)

Lemma term_uncurry_change (Z A U Y D V : Ty B)
    (k : P Z ⇒ P (ty_arr A U)) (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
  : TermUncurryN Y D V ((TermFunctionMapN A D U V q r ∘Nv k) ∘Nv p) ≈N
      TermBinaryChangeN Z A U Y D V (TermUncurryN Z A U k) p q r.
Proof. intros Γ [y d]. exact (term_function_map_β A D U V q r (k Γ (p Γ y)) d). Qed.

(** Recovery of uncurrying agrees with original source uncurrying. Only
    the existing source beta and accepted recovery/curry square are used. *)

(** 反柯里化的恢复与原源反柯里化相等；仅使用已有源 β 及已接收恢复/柯里化方形。 *)

Lemma term_uncurry_binary_sub (Z A U : Ty B) (k : P Z ⇒ P (ty_arr A U))
  : TermBinarySub Z A U (TermUncurryN Z A U k) ≈
      @uncurry T _ _ A U Z (term_syntax_preimage k).
Proof.
  transitivity (@uncurry T _ _ A U Z
    (@curry T _ _ A U Z (TermBinarySub Z A U (TermUncurryN Z A U k)))).
  - symmetry. exact (@exp_β T _ _ A U Z
      (TermBinarySub Z A U (TermUncurryN Z A U k))).
  - refine (@exp_uncurry_proper T _ _ A U Z _ _ _).
    transitivity (term_syntax_preimage (TermRepresentableCurryN Z A U (TermUncurryN Z A U k))).
    + symmetry. exact (term_binary_curry_sub Z A U (TermUncurryN Z A U k)).
    + exact (@term_syntax_preimage_proper B Z (ty_arr A U) _ _ (term_curry_uncurry Z A U k)).
Qed.

End TermTransposition.

End TermPresheafTransposition.
