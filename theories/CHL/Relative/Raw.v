From Cats Require Export
  STLC.Context
  STLC.RenamingCategory
  STLC.Category.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Functor.Core
  Cat.Natural.

(** * Substitutions before the Equations

    Intrinsic variables account for alpha conversion.
    Compare raw substitutions by pointwise equality of
    trees. The quotient functor changes only hom equality. *)

(** * 加入等式前的代换

    内在类型化变量已经处理 α 换名。原始代换按语法树逐点相等
    比较。商函子只改变态射的相等关系。 *)

#[program]
Definition RawSubS@{b r +} {B : Type@{b}} (Δ Γ : Ctx B)
  : SetC@{b r}
  := MakeSetC (Sub Δ Γ) {|set_equiv := @SubEq B Δ Γ|}.

#[program]
Definition RawCtxCat@{b r l +} (B : Type@{b})
  : Cat@{b b r l l}
  := MakeCat (Ctx B)
    {|CatHomSet := RawSubS
    ; cat_id _ := sub_id
    ; cat_comp _ _ _ := sub_comp
    ; cat_comp_proper _ _ _ σ σ' H τ τ' K A x :=
        sub_comp_proper σ σ' H τ τ' K A x
    |}.
Next Obligation. apply sub_comp_id_r. Qed.
Next Obligation. apply sub_comp_id_l. Qed.
Next Obligation. apply sub_comp_assoc. Qed.

#[program]
Definition RawCtxCat_HasTerminal (B : Type)
  : HasTerminal (RawCtxCat B)
  := {|Term := ctx_empty|}.
Next Obligation.
  intro Γ. exists sub_empty. split; [exact I |].
  intros σ _. apply sub_empty_unique.
Defined.

#[program]
Definition RawCtxCat_HasProduct (B : Type)
  : HasProduct (RawCtxCat B)
  :=
  {|Prod := CtxAppend
  ; π1 Γ Δ := RenSub (ren_append_l Γ Δ)
  ; π2 Γ Δ := RenSub (ren_append_r Γ Δ)
  |}.
Next Obligation.
  intros Θ σ τ. exists (sub_append σ τ). split.
  - split; intros A x; [apply sub_append_β1 | apply sub_append_β2].
  - intros υ [p q]. symmetry. etransitivity; [|apply sub_append_η].
    apply sub_append_proper; symmetry; assumption.
Defined.

(** Include renamings as variable assignments, then pass to
    beta/eta equality. Both stages preserve the actual trees. *)

(** 将重命名嵌入为变量赋值，再转到 βη 相等。
    两个阶段都保留实际语法树。 *)

#[program]
Definition RenamingToRawF@{b r a l +} (B : Type@{b})
  : Fct (RenamingCat B : Cat@{b b r l l})
    (RawCtxCat B : Cat@{b b a l l})
  := MakeFct
    {|fobj Γ := Γ
    ; fmap _ _ := RenSub
    ; isFct :=
      {|fmap_proper _ _ := RenSub_proper
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros A x. reflexivity. Qed.
Next Obligation. intros A x. reflexivity. Qed.

#[program]
Definition RawQuotientF@{b a e l +} (B : Type@{b})
  : Fct (RawCtxCat B : Cat@{b b a l l}) (CtxCat@{b e l} B)
  := MakeFct
    {|fobj Γ := Γ
    ; fmap _ _ σ := σ
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros σ τ h. apply sub_tm_eq_of_eq. exact h. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

Definition quotient_full (B : Type)
  : is_full (RawQuotientF B).
Proof. intros Γ Δ σ. exists σ. reflexivity. Defined.

Definition raw_factorization (B : Type)
  : RawQuotientF B ∘F RenamingToRawF B ≅N RenamingToContextF B.
Proof.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ X, id).
  - intros X Y f. rewrite comp_id_l, comp_id_r. reflexivity.
  - intro X. exists id. split; apply comp_id_l.
Defined.
