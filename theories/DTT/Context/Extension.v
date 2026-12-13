From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  DTT.CwF.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Hom
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat.

(** * Context Extensions Represent Substitutions with a Term *)

(** * 上下文扩张表示带项的替换 *)

Section ContextPairs.
Context {C : Cat} (T : Fct (C^op) FamCat).

(** For a fixed type, substitution is respectful in the base arrow. *)

(** 固定类型后，替换对基底箭头保相等。 *)

Program Definition ty_sub_at_resp {Γ Δ : @Ob C} (A : Ty T Γ)
  : HomSet Δ Γ →r Ty T Δ
  := MakeFunS_resp {|resp_func σ := A[σ]Ty[T]|}.
Next Obligation. intros σ σ' H. exact (ty_sub_equiv T H A). Defined.

(** Terms over the family of types obtained by varying a base substitution. *)

(** 随基底替换变化所得类型族上的项。 *)

Definition SubstitutionTerms {Γ : @Ob C} (A : Ty T Γ) (Δ : @Ob C)
  : FamS (HomSet Δ Γ)
  := (Tm T Δ)[ty_sub_at_resp A]S.

(** The dependent-sum setoid of substitutions paired with a term of the
    substituted type. *)

(** 替换及其替换类型中的项组成的依赖和广集。 *)

Definition ContextPairS {Γ : @Ob C} (A : Ty T Γ) (Δ : @Ob C)
  : SetC
  := SigS (HomSet Δ Γ) (SubstitutionTerms A Δ).

(** Reindex a substitution-term pair, converting its term by composition
    coherence. *)

(** 重索引替换与项的配对，并通过复合相干性转换项。 *)

Program Definition context_pair_sub_resp {Γ Δ Θ : @Ob C} (A : Ty T Γ)
    (τ : Hom Θ Δ)
  : ContextPairS A Δ →r ContextPairS A Θ
  := MakeFunS_resp
    {|resp_func x := (x.1 ∘ τ; ty_sub_comp T x.1 τ A ▸[T] x.2[τ]Tm[T])
    |}.
Next Obligation.
  intros [σ t] [σ' u] [H Ht].
  pose (Hτ := @comp_proper C _ _ _ σ σ' H τ τ (reflexivity τ)).
  exists Hτ.
  change (ty_sub_equiv T Hτ A ▸[T]
    (ty_sub_comp T σ τ A ▸[T] t[τ]Tm[T]) ≈S
    ty_sub_comp T σ' τ A ▸[T] u[τ]Tm[T]).
  transitivity (ty_sub_comp T σ' τ A ▸[T]
    (func_proper (ty_sub T τ) _ _ (ty_sub_equiv T H A) ▸[T] t[τ]Tm[T])).
  - transitivity (transitivity (ty_sub_comp T σ τ A) (ty_sub_equiv T Hτ A)
      ▸[T] t[τ]Tm[T]).
    + symmetry. apply tm_conv_comp.
    + apply tm_conv_comp.
  - apply func_proper. transitivity ((ty_sub_equiv T H A ▸[T] t)[τ]Tm[T]).
    + symmetry. apply tm_sub_conv.
    + apply func_proper. exact Ht.
Defined.

End ContextPairs.

Notation "x '[' τ ']Pair[' T ',' A ']'"
  := (context_pair_sub_resp T A τ x)
  (at level 1, left associativity,
    format "x [ τ ]Pair[ T ,  A ]")
  : cat_scope.

(** ** Substitution of Context-Term Pairs

    Fix a family-valued presheaf [T] without choosing context extensions.
    Substitution on pairs of a base map and a term forms a presheaf. *)

(** ** 上下文与项配对的替换

    固定族值预层 [T]，不选取上下文扩张；由基底映射和项组成的配对在替换下构成预层。 *)

Section ContextPairPresheaf.
Context {C : Cat} (T : Fct (C^op) FamCat).

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance context_pair_sub_proper {Γ Δ Θ : @Ob C} (A : Ty T Γ)
  : Proper (HomEq ==> FunEq) (context_pair_sub_resp T A (Δ := Δ) (Θ := Θ)).
Proof.
  intros τ τ' H [σ t].
  pose (Hσ := @comp_proper C _ _ _ σ σ (reflexivity σ) τ τ' H).
  exists Hσ.
  change (ty_sub_equiv T Hσ A ▸[T]
    (ty_sub_comp T σ τ A ▸[T] t[τ]Tm[T]) ≈S
    ty_sub_comp T σ τ' A ▸[T] t[τ']Tm[T]).
  transitivity (ty_sub_comp T σ τ' A ▸[T]
    (ty_sub_equiv T H A[σ]Ty[T] ▸[T] t[τ]Tm[T])).
  - transitivity (transitivity (ty_sub_comp T σ τ A) (ty_sub_equiv T Hσ A)
      ▸[T] t[τ]Tm[T]).
    + symmetry. apply tm_conv_comp.
    + apply tm_conv_comp.
  - apply func_proper. apply tm_sub_equiv.
Defined.

(** Identity substitution preserves substitution-term pairs up to designated
    equality. *)

(** 恒等替换在指定相等下保持替换与项的配对。 *)

Theorem context_pair_sub_id {Γ Δ : @Ob C} (A : Ty T Γ) (x : ContextPairS T A Δ)
  : x[id]Pair[T, A] ≈S x.
Proof.
  destruct x as [σ t]. exists (comp_id_r σ).
  change (ty_sub_equiv T (comp_id_r σ) A ▸[T]
    (ty_sub_comp T σ id A ▸[T] t[id]Tm[T]) ≈S t).
  transitivity (ty_sub_id T A[σ]Ty[T] ▸[T] t[id]Tm[T]).
  - symmetry. apply tm_conv_comp.
  - apply tm_sub_id.
Defined.

(** Successive substitutions of a pair agree with substitution by their
    composite. *)

(** 配对的连续替换等于沿复合的替换。 *)

Theorem context_pair_sub_comp {Γ Δ Θ Ξ : @Ob C} (A : Ty T Γ)
    (τ : Hom Θ Δ) (υ : Hom Ξ Θ) (x : ContextPairS T A Δ)
  : x[τ ∘ υ]Pair[T, A] ≈S x[τ]Pair[T, A][υ]Pair[T, A].
Proof.
  destruct x as [σ t]. pose (H := symmetry (comp_assoc σ τ υ)). exists H.
  change (ty_sub_equiv T H A ▸[T]
    (ty_sub_comp T σ (τ ∘ υ) A ▸[T] t[τ ∘ υ]Tm[T]) ≈S
    ty_sub_comp T (σ ∘ τ) υ A ▸[T]
      (ty_sub_comp T σ τ A ▸[T] t[τ]Tm[T])[υ]Tm[T]).
  transitivity (ty_sub_equiv T H A ▸[T]
    (ty_sub_comp T σ (τ ∘ υ) A ▸[T]
      (ty_sub_comp T τ υ A[σ]Ty[T] ▸[T] t[τ]Tm[T][υ]Tm[T]))).
  - apply func_proper. apply func_proper. symmetry. apply tm_sub_comp.
  - transitivity (transitivity (ty_sub_comp T τ υ A[σ]Ty[T])
      (transitivity (ty_sub_comp T σ (τ ∘ υ) A) (ty_sub_equiv T H A))
      ▸[T] t[τ]Tm[T][υ]Tm[T]).
    + transitivity (ty_sub_equiv T H A ▸[T]
        (transitivity (ty_sub_comp T τ υ A[σ]Ty[T])
          (ty_sub_comp T σ (τ ∘ υ) A) ▸[T] t[τ]Tm[T][υ]Tm[T])).
      * apply func_proper. symmetry. apply tm_conv_comp.
      * symmetry. apply tm_conv_comp.
    + transitivity (ty_sub_comp T (σ ∘ τ) υ A ▸[T]
        (func_proper (ty_sub T υ) _ _ (ty_sub_comp T σ τ A)
          ▸[T] t[τ]Tm[T][υ]Tm[T])).
      * apply tm_conv_comp.
      * apply func_proper. symmetry. apply tm_sub_conv.
Defined.

(** The presheaf of substitutions equipped with a term. *)

(** 带项替换所组成的预层。 *)

Program Definition ContextPairF {Γ : @Ob C} (A : Ty T Γ)
  : Fct (C^op) SetCat
  := MakeFct
    {|fobj := ContextPairS T A
    ; fmap Δ Θ τ := context_pair_sub_resp T A τ
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros τ τ' H x. exact (context_pair_sub_proper A τ τ' H x). Qed.
Next Obligation. intros x. apply context_pair_sub_id. Qed.
Next Obligation. intros x. apply context_pair_sub_comp. Qed.

End ContextPairPresheaf.

(** ** Context Extensions Represent Pairs

    Now assume chosen context extensions for [T]. Compare arrows into an
    extension with base-map and term pairs, and assemble the natural
    representation isomorphism. *)

(** ** 上下文扩张表示配对

    现在假定 [T] 具有选定上下文扩张，比较指向扩张的箭头与基底映射、项的配对，并组装自然表示同构。 *)

Section ContextRepresentation.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** Pairing as a respectful map from substitution-term data to context arrows. *)

(** 配对作为从替换与项数据到上下文箭头的保相等映射。 *)

Program Definition context_pair_resp {Γ : @Ob C} (A : Ty T Γ) (Δ : @Ob C)
  : ContextPairS T A Δ →r HomSet Δ (Γ ▹[T] A)
  := MakeFunS_resp
    {|resp_func x := ⟨x.1
    ; x.2⟩[T, A]
    |}.
Next Obligation.
  intros [σ t] [σ' u] [H Ht]. apply (context_pair_equiv T A H). exact Ht.
Defined.

(** Recover substitution-term data from a context-extension arrow. *)

(** 从上下文扩张箭头恢复替换与项的数据。 *)

Program Definition context_unpair_resp {Γ : @Ob C} (A : Ty T Γ) (Δ : @Ob C)
  : HomSet Δ (Γ ▹[T] A) →r ContextPairS T A Δ
  := MakeFunS_resp
    {|resp_func h := (context_proj T A; context_var T A)[h]Pair[T, A]|}.
Next Obligation.
  intros h h' H. exact (context_pair_sub_proper T A h h' H
    (context_proj T A; context_var T A)).
Defined.

(** Context-extension arrows are isomorphic to substitution-term data as
    setoids. *)

(** 上下文扩张箭头广集同构于替换与项的数据广集。 *)

Definition context_extension_iso {Γ : @Ob C} (A : Ty T Γ) (Δ : @Ob C)
  : HomSet Δ (Γ ▹[T] A) ≅[SetCat] ContextPairS T A Δ.
Proof.
  exists (context_unpair_resp A Δ), (context_pair_resp A Δ). split.
  - intros h. symmetry. apply context_pair_η.
  - intros [σ t]. exists (context_pair_β1 T A σ t).
    change (ty_sub_equiv T (context_pair_β1 T A σ t) A ▸[T]
      (ty_sub_comp T (context_proj T A) ⟨σ; t⟩[T, A] A ▸[T]
        (context_var T A)[⟨σ; t⟩[T, A]]Tm[T]) ≈S t).
    transitivity (ty_sub_comm T A (context_proj T A) ⟨σ; t⟩[T, A]
      (context_pair_β1 T A σ t) ▸[T] (context_var T A)[⟨σ; t⟩[T, A]]Tm[T]).
    + symmetry. apply tm_conv_comp.
    + apply context_pair_β2.
Defined.

(** Pairing reflects equality of terms over the same base substitution.
    Comparing the generic terms directly retains independent term and hom
    sizes. *)

(** 固定基底替换时，配对反映项相等；直接比较泛项以保留独立项／Hom 大小。 *)

Theorem context_pair_inj {Γ Δ : @Ob C} (A : Ty T Γ) (σ : Hom Δ Γ)
    (t u : Tm T Δ A[σ]Ty[T])
  : ⟨σ; t⟩[T, A] ≈ ⟨σ; u⟩[T, A] → t ≈S u.
Proof.
  intros H.
  transitivity (ty_sub_comm T A (context_proj T A) ⟨σ; t⟩[T, A]
    (context_pair_β1 T A σ t) ▸[T]
      (context_var T A)[⟨σ; t⟩[T, A]]Tm[T]).
  - symmetry. apply context_pair_β2.
  - transitivity (ty_sub_comm T A (context_proj T A) ⟨σ; u⟩[T, A]
      (context_pair_β1 T A σ u) ▸[T]
        (ty_sub_equiv T H A[context_proj T A]Ty[T] ▸[T]
          (context_var T A)[⟨σ; t⟩[T, A]]Tm[T])).
    + apply tm_conv_comp.
    + transitivity (ty_sub_comm T A (context_proj T A) ⟨σ; u⟩[T, A]
        (context_pair_β1 T A σ u) ▸[T]
          (context_var T A)[⟨σ; u⟩[T, A]]Tm[T]).
      * apply func_proper. apply tm_sub_equiv.
      * apply context_pair_β2.
Qed.

(** Eta with an arbitrary equivalent base map, retaining its witness. *)

(** 对任意等价基底映射的 η 律保留其相等见证。 *)

Theorem context_pair_η_base {Γ Δ : @Ob C} (A : Ty T Γ)
    (h : Hom Δ (Γ ▹[T] A)) (σ : Hom Δ Γ) (H : context_proj T A ∘ h ≈ σ)
  : h ≈ ⟨σ; ty_sub_comm T A (context_proj T A) h H
      ▸[T] (context_var T A)[h]Tm[T]⟩[T, A].
Proof. apply context_pair_unique. exists H. reflexivity. Qed.

(** The representing map evaluates the generic pair along a substitution. *)

(** 表示映射沿替换求值泛配对。 *)

Program Definition context_extensionN {Γ : @Ob C} (A : Ty T Γ)
  : Hom(-, Γ ▹[T] A) ⇒ ContextPairF T A
  := MakeNat {|nt Δ := context_unpair_resp A Δ|} {|nat_naturality := _|}.
Next Obligation.
  intros h. change ((context_proj T A; context_var T A)[h ∘ f]Pair[T, A]
    ≈S (context_proj T A; context_var T A)[h]Pair[T, A][f]Pair[T, A]).
  apply context_pair_sub_comp.
Qed.

(** The context-extension representation is natural in the source context. *)

(** 上下文扩张的表示在源上下文上自然。 *)

Definition context_extension_nat_iso {Γ : @Ob C} (A : Ty T Γ)
  : Hom(-, Γ ▹[T] A) ≅N ContextPairF T A.
Proof.
  exists (context_extensionN A). intros Δ.
  exists (context_pair_resp A Δ). exact (context_extension_iso A Δ).2.2.
Defined.

(** Pairing is the inverse natural transformation of the extension
    representation. *)

(** 配对是扩张表示的逆自然变换。 *)

Definition context_pairN {Γ : @Ob C} (A : Ty T Γ)
  : ContextPairF T A ⇒ Hom(-, Γ ▹[T] A)
  := (context_extensionN A) ^-1N (context_extension_nat_iso A).2.

(** Pairing commutes with substitution. The extension universal property
    and coherent term substitution retain independent term and hom sizes. *)

(** 配对与替换交换；扩张泛性质及相干项替换保留独立项／Hom 大小。 *)

Theorem context_pair_comp {Γ Δ Θ : @Ob C} (A : Ty T Γ)
    (σ : Hom Δ Γ) (t : Tm T Δ A[σ]Ty[T]) (τ : Hom Θ Δ)
  : ⟨σ; t⟩[T, A] ∘ τ ≈
      ⟨σ ∘ τ; ty_sub_comp T σ τ A ▸[T] t[τ]Tm[T]⟩[T, A].
Proof.
  assert (Hbase : context_proj T A ∘ (⟨σ; t⟩[T, A] ∘ τ) ≈ σ ∘ τ).
  { rewrite <- comp_assoc, context_pair_β1. reflexivity. }
  refine (context_pair_unique T A (σ ∘ τ)
    (ty_sub_comp T σ τ A ▸[T] t[τ]Tm[T]) (⟨σ; t⟩[T, A] ∘ τ) _).
  exists Hbase.
  transitivity (ty_sub_comm T A (context_proj T A)
    (⟨σ; t⟩[T, A] ∘ τ) Hbase ▸[T]
      (ty_sub_comp T ⟨σ; t⟩[T, A] τ A[context_proj T A]Ty[T]
        ▸[T] (context_var T A)[⟨σ; t⟩[T, A]]Tm[T][τ]Tm[T])).
  - apply func_proper. symmetry. apply tm_sub_comp.
  - transitivity (ty_sub_comp T σ τ A ▸[T]
      ((ty_sub_comm T A (context_proj T A) ⟨σ; t⟩[T, A]
        (context_pair_β1 T A σ t))[τ]Eq[T]
        ▸[T] (context_var T A)[⟨σ; t⟩[T, A]]Tm[T][τ]Tm[T])).
    + transitivity (transitivity
        (ty_sub_comp T ⟨σ; t⟩[T, A] τ A[context_proj T A]Ty[T])
        (ty_sub_comm T A (context_proj T A) (⟨σ; t⟩[T, A] ∘ τ) Hbase)
        ▸[T] (context_var T A)[⟨σ; t⟩[T, A]]Tm[T][τ]Tm[T]).
      * symmetry. apply tm_conv_comp.
      * apply tm_conv_comp.
    + transitivity (ty_sub_comp T σ τ A ▸[T]
        ((ty_sub_comm T A (context_proj T A) ⟨σ; t⟩[T, A]
          (context_pair_β1 T A σ t) ▸[T]
          (context_var T A)[⟨σ; t⟩[T, A]]Tm[T])[τ]Tm[T])).
      * apply func_proper. symmetry. apply tm_sub_conv.
      * apply func_proper. apply func_proper. apply context_pair_β2.
Qed.

End ContextRepresentation.
