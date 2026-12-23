From Cats Require Import
  STLC.TermBinarySubstitution
  STLC.TermBinaryRecovery
  STLC.TermFunctionMap
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TermEmbedding
  STLC.TypeCategory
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

(** * Curry Coherence for All Three Syntax Substitutions *)

(** * 三种语法代换的柯里化相干性 *)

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
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance syntax_exponentials : HasExponential syntax_products := TyCat_HasExponential B.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.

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
  : @curry T syntax_products syntax_exponentials D V Y
      (TermBinarySub Y D V (TermBinaryChangeN Z A U Y D V α p q r)) ≈
      @exp_dimap T syntax_products syntax_exponentials A D U V
        (term_syntax_preimage q) (term_syntax_preimage r) ∘
      @curry T syntax_products syntax_exponentials A U Z (TermBinarySub Z A U α) ∘
      term_syntax_preimage p.
Proof.
  rewrite (term_binary_sub_change Z A U Y D V α p q r).
  pose (p0 := (term_syntax_preimage p : @Hom T Y Z)).
  pose (q0 := (term_syntax_preimage q : @Hom T D A)).
  pose (r0 := (term_syntax_preimage r : @Hom T U V)).
  pose (σ := TermBinarySub Z A U α).
  pose proof (@cross_comp T syntax_products Y D Z D Z A id q0 p0 id) as K.
  rewrite comp_id_l, comp_id_r in K.
  transitivity (@curry T syntax_products syntax_exponentials D V Y
    ((r0 ∘ σ ∘ (@cross T syntax_products Z D Z A id q0)) ∘
      (@cross T syntax_products Y D Z D p0 id))).
  - apply exp_curry_proper. rewrite !comp_assoc, <- K. reflexivity.
  - rewrite (@exp_curry_comp_r T syntax_products syntax_exponentials D V Z Y
      (r0 ∘ σ ∘ (@cross T syntax_products Z D Z A id q0)) p0).
    rewrite (@exp_curry_dimap T syntax_products syntax_exponentials A D U V Z q0 r0 σ).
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
