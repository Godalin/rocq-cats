From Cats Require Import
  STLC.TermPresheaf
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Diagram.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural
  Cat.Product.Core
  Instance.Set.Core
  Instance.Set.Product
  Instance.Set.Terminal.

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
Local Instance term_set_products : HasProduct SetCat@{b e _ k} := SetCat_HasProduct.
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
