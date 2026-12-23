From Cats Require Import
  STLC.TermEmbedding
  STLC.TermCartesianPresheaf
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Product.Transport
  Cat.Terminal.
From Cats.Set.Category Require Import
  Core
  Product
  Terminal.

(** * Finite-Product Preservation of the Term Representation *)

(** * 项表示的有限积保持性 *)

(** ** Transporting the existing pointwise cones

    Fix the original syntax choices and pointwise setoid products. The
    accepted term comparisons transport the existing universal properties;
    they do not select a new syntax Hom or a semantic model. Preservation
    is an explicit value, never an automatically enabled instance. *)

(** ** 运输已有逐点锥

    固定原语法选择及逐点广集积。已接收的项比较运输已有泛性质，不选择新的
    语法 Hom 或语义模型。保持性为显式值，不自动启用实例。 *)

Section TermCartesianEmbedding.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.
Let F : Fct T N := TermSyntaxF.
Local Instance syntax_terminal : HasTerminal T := TyCat_HasTerminal B.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance diagram_terminal : HasTerminal N := FctCat_HasTerminal (C^op) SetCat@{b e _ l}.
Local Instance diagram_products : HasProduct N := FctCat_HasProduct (C^op) SetCat@{b e _ l}.

(** Transport the pointwise terminal along the original unit comparison. *)

(** 沿原单位比较运输逐点终对象。 *)

Definition term_syntax_terminal : is_terminal (C := N) (P ty_unit)
  := terminal_iso terminal_universal
      (iso_symm ((TermUnitN; nat_iso_is_iso TermUnitN term_unit_nat_iso.2)
        : @iso N (P ty_unit) (@Term N diagram_terminal))).

(** Transport the pointwise product apex along the original pairing inverse.
    Projection boundaries use product beta, not native equality. *)

(** 沿原配对逆运输逐点积顶点。投影边界使用积 β，而非原生相等。 *)

Definition term_syntax_product (A U : Ty B)
  : is_product (C := N) (P A) (P U) (P (ty_prod A U))
      (fmap F (@π1 T syntax_products A U)) (fmap F (@π2 T syntax_products A U)).
Proof.
  refine (product_apex_iso product_universal
    (iso_symm ((TermProductSplitN A U; nat_iso_is_iso _ (term_product_nat_iso A U).2)
      : @iso N (P (ty_prod A U)) (@Prod N diagram_products (P A) (P U))))
    _ _ _ _).
  - intros Γ [a u]. change (TmEq@{b e _} (tm_fst (tm_pair a u)) a). apply tm_eq_product_β1.
  - intros Γ [a u]. change (TmEq@{b e _} (tm_snd (tm_pair a u)) u). apply tm_eq_product_β2.
Defined.

(** The unit comparison supplies terminal preservation. *)

(** 单位比较给出终对象保持性。 *)

Program Definition TermSyntax_PreservesTerminal : PreservesTerminal F
  := {|fct_terminal := term_syntax_terminal|}.

(** The pairing inverse supplies binary-product preservation. *)

(** 配对逆给出二元积保持性。 *)

Program Definition TermSyntax_PreservesProduct : PreservesProduct F
  := {|fct_product := term_syntax_product|}.

(** Assemble both witnesses without a global registration. *)

(** 组装两份见证，不进行全局注册。 *)

Program Definition TermSyntax_IsCartF : IsCartF F
  :=
  {|IsCartF_preservesTerminal := TermSyntax_PreservesTerminal
  ; IsCartF_preservesProduct := TermSyntax_PreservesProduct
  |}.

(** Canonical product comparison of this explicitly enabled preservation. *)

(** 此显式保持性的规范积比较。 *)

Definition TermSyntaxProductIso (A U : Ty B)
  : @iso N (P (ty_prod A U)) (@Prod N diagram_products (P A) (P U))
  := fct_product_iso F (HF := TermSyntax_PreservesProduct) A U.

(** Its forward map is the original term splitter in specified equality. *)

(** 其正向映射按指定相等为原项拆分。 *)

Lemma term_syntax_product_forward (A U : Ty B)
  : (TermSyntaxProductIso A U).1 ≈N TermProductSplitN A U.
Proof. intros Γ t. split; reflexivity. Qed.

(** The canonical inverse retains the original actual pairing operation. *)

(** 规范逆保留原实际配对运算。 *)

Lemma term_syntax_product_inverse (A U : Ty B)
  : (TermSyntaxProductIso A U).2.1 ≈N TermProductPairN A U.
Proof. intros Γ [a u]. reflexivity. Qed.

End TermCartesianEmbedding.
