From Cats Require Import
  STLC.TermPresheaf
  STLC.TermFunctionMap
  STLC.TermFunctionIso
  STLC.TermIsoReflection
  STLC.TermEmbedding
  STLC.TypeCategory
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Induced
  Cat.Functor.Core
  Cat.Functor.FullyFaithful.
From Cats.Set.Category Require Import Core.

(** * Actual Syntax Action of Two-Sided Function Maps *)

(** * 双边函数映射的实际语法作用 *)

(** ** Reusing the indexed-image inverse

    All objects remain the existing syntax types. Recover actual singleton
    substitutions from the accepted function maps, using the same transparent
    fullness witness. Functor laws transfer identity and composition; no
    exponential or inverse universal property is proved anew. *)

(** ** 复用索引像逆

    所有对象仍为已有语法类型。使用同一透明满性见证，从已接收函数映射恢复
    实际单变量代换。函子律运输恒等及复合，不重新证明指数或逆的泛性质。 *)

Section TermFunctionSyntax.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.
Let F : Fct T N := TermSyntaxF.
Let H : is_fully_faithful F := term_syntax_fully_faithful.
Let I := FullyFaithfulInverseF F H.

(** Recover the actual singleton substitution, not a new syntax Hom. *)

(** 恢复实际单变量代换，而非新的语法 Hom。 *)

Definition TermFunctionSub (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : @Hom T (ty_arr A U) (ty_arr D V)
  := @fmap _ _ I (ty_arr A U) (ty_arr D V) (TermFunctionMapN A D U V d g).

(** The image recovers the supplied two-sided action in specified equality. *)

(** 像按指定相等恢复所给双边作用。 *)

Lemma term_function_sub_image (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : fmap F (TermFunctionSub A D U V d g) ≈N TermFunctionMapN A D U V d g.
Proof. exact (fully_faithful_image_preimage F H (TermFunctionMapN A D U V d g)). Qed.

(** Application of the recovered syntax keeps both actual supplied maps. *)

(** 恢复语法的应用保留两个实际所给映射。 *)

Lemma term_function_sub_β (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
    {Γ : Ctx B} (f : Tm Γ (ty_arr A U)) (a : Tm Γ D)
  : TmEq@{b e _} (tm_app (fmap F (TermFunctionSub A D U V d g) Γ f) a)
      (g Γ (tm_app f (d Γ a))).
Proof.
  exact (tm_eq_trans
    (tm_eq_app (term_function_sub_image A D U V d g Γ f) (tm_eq_refl a))
    (term_function_map_β A D U V d g f a)).
Qed.

(** Respectfulness is inherited from the inverse functor and existing map. *)

(** 保相等性继承自逆函子及已有映射。 *)

Global Instance term_function_sub_proper (A D U V : Ty B)
  : Proper (NatEq ==> NatEq ==> @HomEq T (ty_arr A U) (ty_arr D V))
      (TermFunctionSub A D U V).
Proof.
  intros d d' K g g' L. unfold TermFunctionSub. apply (@fmap_proper (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _).
  exact (term_function_map_proper A D U V d d' K g g' L).
Qed.

(** The actual substitution respects identity by the old inverse functor law. *)

(** 实际代换通过原逆函子律保持恒等。 *)

Lemma term_function_sub_id (A U : Ty B)
  : TermFunctionSub A A U U IdN IdN ≈ @id T (ty_arr A U).
Proof.
  transitivity (@fmap _ _ I (ty_arr A U) (ty_arr A U) IdN).
  - unfold TermFunctionSub. apply (@fmap_proper (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _). exact (term_function_map_id A U).
  - exact (@fmap_id (InducedCat T F) T I (@fmap _ _ I) (isFct I) (ty_arr A U)).
Qed.

(** Contravariant arguments and covariant results retain their order when
    transferred to actual syntax composition. *)

(** 反变参数与协变结果运输到实际语法复合时保留其顺序。 *)

Lemma term_function_sub_comp (A D E U V W : Ty B)
    (d : P D ⇒ P A) (j : P E ⇒ P D) (g : P U ⇒ P V) (h : P V ⇒ P W)
  : TermFunctionSub A E U W (d ∘Nv j) (h ∘Nv g) ≈
      TermFunctionSub D E V W j h ∘ TermFunctionSub A D U V d g.
Proof.
  transitivity (@fmap _ _ I (ty_arr A U) (ty_arr E W)
    (TermFunctionMapN D E V W j h ∘Nv TermFunctionMapN A D U V d g)).
  - unfold TermFunctionSub. apply (@fmap_proper (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _). exact (term_function_map_comp A D E U V W d j g h).
  - exact (@fmap_comp (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _ _).
Qed.

(** Reflect the existing chosen function isomorphism with its original inverse. *)

(** 反射已有选定函数同构及其原逆。 *)

Definition TermFunctionSyntaxIso (A D U V : Ty B)
    (d : P D ≅N P A) (g : P U ≅N P V)
  : ty_arr A U ≅[T] ty_arr D V
  := TermSyntaxIsoOfNat (ty_arr A U) (ty_arr D V) (TermFunctionNatIso A D U V d g).

End TermFunctionSyntax.
