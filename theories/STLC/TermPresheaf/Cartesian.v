From Cats Require Import
  STLC.TermPresheaf.Core
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Diagram.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural
  Cat.Product.Core
  STLC.TermPresheaf.Embedding
  STLC.Types.Category
  Cat.Functor.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Product.Transport
  Cat.Terminal.
From Cats.Set.Category Require Import
  Core
  Product
  Terminal.

#[local]
Existing Instances TyCat_HasTerminal TyCat_HasProduct.

(** * Finite Products of Full-Substitution Syntax *)

(** * 全代换语法的有限积 *)

(** ** Comparisons from the original syntax equations

    Fix the context category and an independent respectful-map packaging
    bound. The original term constructors commute with substitution.
    Their beta/eta laws compare term presheaves with the pointwise unit
    and product; no new universal property or semantic action is assumed. *)

(** ** 由原语法方程得到比较

    固定上下文范畴及独立的保相等映射打包界。原项构造与代换交换，
    其 βη 律将项预层与逐点单位及积比较；不假设新的泛性质或语义作用。 *)

Section TermCartesianPresheaf.
Universes b e l k.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ k} := TmSubstitutionPsh A.
Local Open Scope stlc_tm_scope.

(** Split an actual product term using its two projections. *)

(** 用两个投影拆分实际积项。 *)

Program Definition TermProductSplitN (A U : Ty B)
  : P (ty_prod A U) ⇒ PointwiseProductF (P A) (P U)
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func t := (tm_fst t, tm_snd t)|}|}
    {|nat_naturality := _|}.
Next Obligation. intros t u H. split; [apply tm_eq_fst | apply tm_eq_snd]; exact H. Qed.
Next Obligation. intros t. split; reflexivity. Qed.

(** Pair the original component terms, retaining their syntax trees. *)

(** 配对原分量项，保留其语法树。 *)

Program Definition TermProductPairN (A U : Ty B)
  : PointwiseProductF (P A) (P U) ⇒ P (ty_prod A U)
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func z := tm_pair (fst z) (snd z)|}|}
    {|nat_naturality := _|}.
Next Obligation. intros [t u] [v w] [H K]. apply tm_eq_pair; assumption. Qed.
Next Obligation. intros [t u]. reflexivity. Qed.

(** Product eta supplies the backward-forward path, not native term equality. *)

(** 积 η 给出先正后逆路径，而非项的原生相等。 *)

Lemma term_product_split_pair (A U : Ty B)
  : (TermProductPairN A U ∘Nv TermProductSplitN A U) ≈N IdN.
Proof. intros Γ t. apply tm_eq_product_η. Qed.

(** The two beta equations supply the forward-backward path. *)

(** 两个 β 方程给出先逆后正路径。 *)

Lemma term_product_pair_split (A U : Ty B)
  : (TermProductSplitN A U ∘Nv TermProductPairN A U) ≈N IdN.
Proof. intros Γ [t u]. split; [apply tm_eq_product_β1 | apply tm_eq_product_β2]. Qed.

(** Store the actual pairing inverse in the natural comparison. *)

(** 在自然比较中存储实际配对逆。 *)

Definition term_product_nat_iso (A U : Ty B)
  : P (ty_prod A U) ≅N PointwiseProductF (P A) (P U).
Proof.
  exists (TermProductSplitN A U). intros Γ. exists (TermProductPairN A U Γ).
  split; [exact (term_product_split_pair A U Γ) | exact (term_product_pair_split A U Γ)].
Defined.

(** Forget a unit term into the pointwise singleton setoid. *)

(** 将单位项遗忘到逐点单元素广集。 *)

Program Definition TermUnitN
  : P ty_unit ⇒ ConstF (C^op) UnitS@{b e}
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func _ := tt|}|}
    {|nat_naturality := _|}.
Next Obligation. intros t u H. exact tt. Qed.
Next Obligation. intros t. exact tt. Qed.

(** The inverse retains the original unit constructor. *)

(** 逆保留原单位构造子。 *)

Program Definition TermUnitInvN
  : ConstF (C^op) UnitS@{b e} ⇒ P ty_unit
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func _ := tm_unit|}|}
    {|nat_naturality := _|}.
Next Obligation. intros t u H. reflexivity. Qed.
Next Obligation. intros t. reflexivity. Qed.

(** Unit eta and singleton equality give the specified inverse paths. *)

(** 单位 η 与单元素相等给出指定逆路径。 *)

Definition term_unit_nat_iso : P ty_unit ≅N ConstF (C^op) UnitS@{b e}.
Proof.
  exists TermUnitN. intros Γ. exists (TermUnitInvN Γ). split.
  - intros t. symmetry. apply tm_eq_unit_η.
  - intros t. exact tt.
Defined.

End TermCartesianPresheaf.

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
#[local]
Instance diagram_terminal
  : HasTerminal N
  := FctCat_HasTerminal (C^op) SetCat@{b e _ l}.
#[local]
Instance diagram_products
  : HasProduct N
  := FctCat_HasProduct (C^op) SetCat@{b e _ l}.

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
      (fmap F (@π1 T _ A U)) (fmap F (@π2 T _ A U)).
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
