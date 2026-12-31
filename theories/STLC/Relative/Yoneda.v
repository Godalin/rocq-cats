From Cats Require Export
  STLC.Relative.Raw
  STLC.Relative.Comparison.
From Cats Require Import
  Cat.Core
  Cat.CCC.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural
  Cat.Presheaf.Core
  Cat.Presheaf.Kripke
  Cat.Presheaf.Exponential.
From Cats.Set Require Import
  Category.Core
  Category.Product
  Category.Terminal
  Category.Hom.

#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_ren_scope.

(** * Raw Syntax on Substitution Worlds

    The presheaf of terms at [A] presents the representable
    at the singleton containing [A]. Its equality is tree
    equality. Action is simultaneous substitution. *)

(** * 代换世界上的原始语法

    类型 [A] 的项预层给出单变量上下文的可表预层。
    相等采用树相等，作用是同时代换。 *)

#[program]
Definition RawTmS@{b +} {B : Type@{b}} (Γ : Ctx B) (A : Ty B)
  : SetC@{b b}
  := MakeSetC (Tm Γ A)
    {|set_equiv := @eq (Tm Γ A)
    ; set_equivalence := ltac:(split; red; intros; congruence)
    |}.

#[program]
Definition RawTmPsh@{b l +} {B : Type@{b}} (A : Ty B)
  : Fct ((RawCtxCat B : Cat@{b b b l l})^op) SetCat@{b b _ _}
  := MakeFct
    {|fobj Γ := RawTmS Γ A
    ; fmap _ _ σ := MakeFunS_resp {|resp_func t := subst t σ|}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros t u h. destruct h. reflexivity. Qed.
Next Obligation. intros σ τ h t. apply subst_ext. exact h. Qed.
Next Obligation. intro t. apply subst_id. Qed.
Next Obligation. intro t. symmetry. apply subst_comp. Qed.

(** ** Raw Functions

    Application substitutes into the head at each future
    world. Abstraction probes a coherent family at weakening
    with the last variable. *)

(** ** 原始函数

    应用在每个未来世界代换函数头。
    抽象沿弱化以最新变量探测相容函数族。 *)

Section Exponents.
Context {B : Type} (A U : Ty B).
Let P := RawTmPsh A.
Let Q := RawTmPsh U.

#[program]
Definition raw_function {Γ} (t : Tm Γ (ty_arr A U))
  : KripkeFunction P Q Γ
  := MakeKripkeFunction
    {|kripke_apply _ σ a := t[σ] · a|}
    {|kripke_apply_proper := _; kripke_naturality := _|}.
Next Obligation.
  intros σ τ h a b k. destruct k. f_equal. apply subst_ext. exact h.
Qed.
Next Obligation. cbn. f_equal. apply subst_comp. Qed.

#[program]
Definition RawAppN
  : RawTmPsh (ty_arr A U) ⇒ Q ^K P
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func := raw_function|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros t u p. destruct p. reflexivity.
Qed.
Next Obligation.
  intros t Δ σ a. cbn. f_equal. apply subst_comp.
Qed.

#[program]
Definition RawLamN
  : Q ^K P ⇒ RawTmPsh (ty_arr A U)
  := MakeNat
    {|nt Γ := MakeFunS_resp
      {|resp_func k := ƛ (k _ (RenSub wkRen) (# 𝟘))|}|}
    {|nat_naturality := _|}.
Next Obligation. intros f g h. apply f_equal. exact (h _ _ _). Qed.
Next Obligation.
  intro k. cbn. apply f_equal. symmetry.
  etransitivity.
  - exact (@kripke_naturality _ P Q X k k (X ▻ A) (Y ▻ A)
      (RenSub wkRen) (sub_lift f) (# 𝟘)).
  - apply (@kripke_apply_proper _ P Q X k k (Y ▻ A)).
    + intros V x. symmetry. apply subst_ren.
    + reflexivity.
Qed.

End Exponents.

(** ** The Raw Yoneda Interpretation

    For products use pairing and projections on trees.
    Their composite can leave a projection redex. *)

(** ** 原始米田解释

    积使用树上的配对和投影。二者复合可留下投影红式。 *)

Section Yoneda.
Universes b l.
Context (B : Type@{b}).
Let W := RawCtxCat B : Cat@{b b b l l}.
Let C := Psh_CCC@{b b b l b _ _ _ _ _} W.
Let R (A : Ty B) : C := RawTmPsh A.

#[program]
Definition RawConnectives
  : HasRawConnectives (C := C) R
  :=
  {|raw_unit := MakeNat
      {|nt Γ := MakeFunS_resp {|resp_func _ := tm_unit|}|}
      {|nat_naturality := _|}
  ; raw_pair A U := MakeNat
      {|nt Γ := MakeFunS_resp
        {|resp_func p := tm_pair (fst p) (snd p)|}|}
      {|nat_naturality := _|}
  ; raw_split A U := MakeNat
      {|nt Γ := MakeFunS_resp
        {|resp_func p := (tm_fst p, tm_snd p)|}|}
      {|nat_naturality := _|}
  ; raw_lam := RawLamN
  ; raw_app := RawAppN
  |}.
Next Obligation. intros x y h. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intros [x y] [a c] [p q]. cbn in *. congruence. Qed.
Next Obligation. intros [x y]. reflexivity. Qed.
Next Obligation. intros x y p. destruct p. split; reflexivity. Qed.
Next Obligation. intros x. split; reflexivity. Qed.

(** Projections read substitutions one variable at a time.
    The tuple assembles a natural family of such terms. *)

(** 投影逐变量读取代换，元组则组装这样的自然项族。 *)

Let J : Fct (RenamingCat B) C
  := @Embedding W ∘F RenamingToRawF B.

#[program]
Definition RawTuples
  : HasTuples R J
  :=
  {|project_var Γ A x := MakeNat
      {|nt Δ := MakeFunS_resp {|resp_func σ := σ A x|}|}
      {|nat_naturality := _|}
  ; assemble X Γ f := MakeNat
      {|nt Δ := MakeFunS_resp
        {|resp_func a A x := f A x Δ a|}|}
      {|nat_naturality := _|}
  |}.
Next Obligation. intros σ τ p. apply p. Qed.
Next Obligation. intro σ. reflexivity. Qed.
Next Obligation.
  intros a c h A x. exact (func_proper (f A x Δ) a c h).
Qed.
Next Obligation. intros a A x. exact (nat_naturality (f A x) f0 a). Qed.
Next Obligation. intros Θ σ. reflexivity. Qed.
Next Obligation. intros Θ σ. reflexivity. Qed.
Next Obligation. intros Θ σ A x. exact (X0 A x Θ σ). Qed.

End Yoneda.
