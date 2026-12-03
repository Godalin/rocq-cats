From Cats Require Import
  STLC.SubstitutionRepresentation
  STLC.RenamingBaseObstruction
  STLC.Normalization
  STLC.Set
  Cat.Core
  Cat.Natural.

(** * A Substitution Excluding the Old Probe *)

(** * 排除原探针的一个代换 *)

(** ** Testing full substitution naturality

    Keep the original Boolean probe and its normalizer-based observation.
    The context contains a function and its argument. Replacing only the
    argument by its application separates substitution naturality from
    the accepted renaming naturality. This is a syntax consumer, not a
    new semantic model or an independent normalization proof. *)

(** ** 检验全部代换自然性

    保留原布尔探针及其基于正规化器的观察。上下文包含函数及其实参，
    仅把实参替换成应用项就能区分代换自然性与已接收的重命名自然性。
    这是语法消费者，并非新语义模型或独立正规化证明。 *)

Section SubstitutionProbe.
Universes b e l.
Context {B : Type@{b}} (label : B).
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.
Let T := ty_base label.

(** The universal context for one function and one argument. *)

(** 一个函数和一个实参的通用上下文。 *)

Definition ProbeCtx : Ctx B := ∅ ▻ (ty_arr T T) ▻ T.

(** Keep the function variable and assign its application to the argument. *)

(** 保持函数变量，并把其应用赋给实参。 *)

Definition ProbeSub : Sub ProbeCtx ProbeCtx
  := sub_extend (RenSub (@ren_weaken B (∅ ▻ (ty_arr T T)) T))
      ((# (↑v 𝟘)) · (# 𝟘)).

(** Read the original probe at a binary assignment. No new choice of
    semantics or realization witnesses occurs in this syntax projection. *)

(** 在二元赋值处读取原探针；此语法投影不重新选择语义或实现见证。 *)

Definition probe_assignment {Δ : Ctx B} (σ : Sub Δ ProbeCtx) : Tm Δ T
  := base_probe_tm label (λ Γ t, normal_var_head (nf t))
      (σ (ty_arr T T) (↑v 𝟘)) (σ T 𝟘).

(** The original operation cannot be the components of any map natural
    under all substitutions. In particular [ProbeSub] is not a renaming;
    it would force the distinct normal trees [f (f x)] and [f x] equal. *)

(** 原运算不能成为对全部代换自然的映射的分量。[ProbeSub] 不是重命名，
    它将迫使不同的正规树 [f (f x)] 与 [f x] 相等。 *)

Lemma probe_assignment_no_substitution_map
    (α : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} ProbeCtx T)
    (H : ∀ (Δ : Ctx B) (σ : Sub Δ ProbeCtx),
      TmEq@{b e _} (α Δ σ T 𝟘) (probe_assignment σ)) : False.
Proof.
  pose (x := @var_zero B (∅ ▻ (ty_arr T T)) T).
  pose (f := @ren_weaken B (∅ ▻ (ty_arr T T)) T (ty_arr T T) var_zero).
  pose proof (H ProbeCtx sub_id) as Hi.
  pose proof (H ProbeCtx ProbeSub) as Hs.
  change (TmEq@{b e _} (α ProbeCtx sub_id T 𝟘)
    (if normal_var_head (nf ((# 𝟘) : Tm ProbeCtx T))
     then (# (↑v 𝟘)) · (# 𝟘) else (# 𝟘))) in Hi.
  assert (Nv : normal_var_head (nf ((# 𝟘) : Tm ProbeCtx T)) = true).
  { change (normal_var_head (nf (embed_nf (nf_base (ne_var x)))) = true).
    rewrite nf_embed_nf. reflexivity. }
  rewrite Nv in Hi.
  change (TmEq@{b e _} (α ProbeCtx ProbeSub T 𝟘)
    (if normal_var_head (nf (((# (↑v 𝟘)) · (# 𝟘)) : Tm ProbeCtx T))
     then (# (↑v 𝟘)) · ((# (↑v 𝟘)) · (# 𝟘))
     else (# (↑v 𝟘)) · (# 𝟘))) in Hs.
  assert (Na : normal_var_head (nf (((# (↑v 𝟘)) · (# 𝟘)) : Tm ProbeCtx T)) = false).
  { change (normal_var_head (nf (embed_nf
      (nf_base (ne_app (ne_var f) (nf_base (ne_var x)))))) = false).
    rewrite nf_embed_nf. reflexivity. }
  rewrite Na in Hs.
  pose proof (tm_eq_subst Hi ProbeCtx ProbeSub) as K.
  pose proof (substitution_syntax_component α ProbeSub) as N.
  assert (E : TmEq@{b e _}
    (((# (↑v 𝟘)) · ((# (↑v 𝟘)) · (# 𝟘))) : Tm ProbeCtx T)
    ((# (↑v 𝟘)) · (# 𝟘))).
  { exact (tm_eq_trans (tm_eq_sym K) (tm_eq_trans N Hs)). }
  pose proof (nf_tm_eq E) as Q.
  change (nf (embed_nf (nf_base (ne_app (ne_var f)
      (nf_base (ne_app (ne_var f) (nf_base (ne_var x))))))) =
    nf (embed_nf (nf_base (ne_app (ne_var f) (nf_base (ne_var x)))))) in Q.
  rewrite !nf_embed_nf in Q. discriminate.
Qed.

End SubstitutionProbe.
