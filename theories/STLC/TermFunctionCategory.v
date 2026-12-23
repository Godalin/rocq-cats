From Cats Require Import
  Cat.Exponential.ContextCategory
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Exponential.Core
  Cat.Product.Core
  STLC.TermInternalComposition
  STLC.TermEmbedding
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.Set.
From Cats.Set.Category Require Import Core.

(** * Function Maps in a Fixed Syntax Parameter *)

(** * 固定语法参数中的函数映射 *)

(** ** The accepted operations as an explicit category

    Objects remain syntax types and Hom setoids are the original natural
    maps into function-term presheaves. Keep their specified equality and
    selected operations; do not replace the formal Gluing or TyCat Hom.
    The generic fixed-context prerequisite supplies the source category. *)

(** ** 将已接收运算显式组装为范畴

    对象仍为语法类型，Hom 广集为到函数项预层的原自然映射。保留其指定相等
    及选定运算，不替换正式 Gluing 或 TyCat 的 Hom。通用固定上下文前置给出
    源范畴。 *)

Section TermFunctionCategory.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.
Let F : Fct T N := TermSyntaxF.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance syntax_exponentials : HasExponential syntax_products := TyCat_HasExponential B.
Let S (Z : Ty B) := @ExpContextCat T syntax_products syntax_exponentials Z.

(** Explicitly assemble the original natural Hom, identity and composition. *)

(** 显式组装原自然 Hom、恒等与复合。 *)

Program Definition TermFunctionCat (Z : Ty B) : Cat@{b l l l l}
  := MakeCat (Ty B)
    {|CatHomSet A U := @HomSet N (P Z) (P (ty_arr A U))
    ; cat_id A := TermIdentityN Z A
    ; cat_comp A U V := TermComposeN Z A U V
    ; cat_comp_proper A U V := term_compose_proper Z A U V
    ; cat_comp_id_r A U := term_compose_id_r Z A U
    ; cat_comp_id_l A U := term_compose_id_l Z A U
    ; cat_comp_assoc A U V W := term_compose_assoc Z A U V W
    |}.

(** The original representation acts on fixed-context source arrows. *)

(** 原表示作用在固定上下文源箭头上。 *)

Program Definition TermContextSyntaxF (Z : Ty B) : Fct (S Z) (TermFunctionCat Z)
  := MakeFct
    {|fobj A := A
    ; fmap A U σ := @fmap T N F Z (ty_arr A U) σ
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros f g H. exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ f g H).
Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. exact (term_compose_image Z _ _ _ _ _). Qed.

(** Fullness retains the original transparent singleton-term preimage. *)

(** 满性保留原透明单变量项原像。 *)

Definition term_context_syntax_full (Z : Ty B) : is_full (TermContextSyntaxF Z).
Proof.
  intros A U α. exists (term_syntax_preimage α).
  exact (term_syntax_image_preimage α).
Defined.

(** Faithfulness observes the same original substitution equality. *)

(** 忠实性观察同一原代换相等。 *)

Lemma term_context_syntax_faithful (Z : Ty B) : is_faithful (TermContextSyntaxF Z).
Proof.
  intros A U σ τ H. exact (@term_syntax_faithful B Z (ty_arr A U) σ τ H).
Qed.

(** Keep the chosen preimage computational through the complete package. *)

(** 使选定原像经过完整包仍可计算。 *)

Definition term_context_syntax_fully_faithful (Z : Ty B)
  : is_fully_faithful (TermContextSyntaxF Z)
  := (term_context_syntax_full Z, term_context_syntax_faithful Z).

(** Precompose a natural parameter map without changing syntax objects. *)

(** 预合成自然参数映射，不改变语法对象。 *)

Program Definition TermFunctionReindexF {Y Z : Ty B} (p : P Y ⇒ P Z)
  : Fct (TermFunctionCat Z) (TermFunctionCat Y)
  := MakeFct
    {|fobj A := A
    ; fmap A U α :=
      @CompN (C^op) SetCat@{b e _ l} (P Y) (P Z) (P (ty_arr A U)) α p
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g H. apply nat_comp_proper; [exact H | reflexivity]. Qed.
Next Obligation. exact (term_identity_parameter Y Z _ p). Qed.
Next Obligation. exact (term_compose_parameter Y Z _ _ _ _ _ p). Qed.

(** Natural reindexing compares with source reindexing along its actual
    recovered parameter. Components retain the original represented identity. *)

(** 自然重索引与沿实际恢复参数的源重索引比较。分量保留原表示恒等。 *)

Program Definition TermContextReindexIso {Y Z : Ty B} (p : P Y ⇒ P Z)
  : (TermFunctionReindexF p ∘F TermContextSyntaxF Z) ≅N
      (TermContextSyntaxF Y ∘F
        @ExpContextF T syntax_products syntax_exponentials Y Z (term_syntax_preimage p))
  := (MakeNat
    {|nt A := @Cats.Cat.Core.id (TermFunctionCat Y) A|}
    {|nat_naturality := _|}; _).
Next Obligation.
  rewrite term_compose_id_l, term_compose_id_r.
  transitivity (fmap F f ∘Nv fmap F (term_syntax_preimage p)).
  - apply nat_comp_proper; [reflexivity | symmetry; exact (term_syntax_image_preimage p)].
  - symmetry. exact (@fmap_comp T N F (@fmap _ _ F) (isFct F) _ _ _ _ _).
Qed.
Next Obligation.
  intros A. exists (@Cats.Cat.Core.id (TermFunctionCat Y) A). split; apply term_compose_id_l.
Defined.

End TermFunctionCategory.
