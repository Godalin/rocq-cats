From Cats Require Export Cat.Exponential.InternalHom.
From Cats Require Import
  Cat.Product.Core
  Cat.Core
  Cat.Natural
  Cat.Functor.Core.

(** * Categories of Exponential-Valued Arrows in One Context *)

(** * 固定上下文中指数值箭头的范畴 *)

(** ** Reusing internal identities and composition

    Fix products and exponentials, but no terminal object. Objects remain
    those of the base category; the hom from [X] to [Y] is exactly
    [Hom(W, Y^X)], with its original specified equality. Reuse all category
    laws from internal Hom theory, without changing carriers or witnesses. *)

(** ** 复用内部恒等及复合

    固定积与指数，不要求终对象。对象仍取自基底范畴，从 [X] 到 [Y] 的 Hom
    恰为带原指定相等的 [Hom(W, Y^X)]。所有范畴律复用内部 Hom 理论，
    不改变载体或见证。 *)

Section ExpContextCategory.
Universes o h p l.
Context (C : Cat@{o h p l l}) `{HP : !HasProduct C} `{HE : !HasExponential HP}.

(** Explicitly package the existing contextual operations as a category. *)

(** 显式将已有上下文运算打包为范畴。 *)

Program Definition ExpContextCat (W : @Ob C) : Cat@{o h p l l}
  := MakeCat (@Ob C)
    {|CatHomSet X Y := @HomSet C W (@exp C HP HE Y X)
    ; cat_id X := @exp_id C HP HE X W
    ; cat_comp X Y Z := @exp_comp C HP HE W X Y Z
    ; cat_comp_proper X Y Z := @exp_comp_proper C HP HE W X Y Z
    ; cat_comp_id_r X Y := @exp_comp_id_r C HP HE W X Y
    ; cat_comp_id_l X Y := @exp_comp_id_l C HP HE W X Y
    ; cat_comp_assoc X Y Z T := @exp_comp_assoc C HP HE W X Y Z T
    |}.

(** Precompose with the given context arrow; objects are unchanged. *)

(** 预合成给定上下文箭头，对象不变。 *)

Program Definition ExpContextF {V W : @Ob C} (s : Hom V W)
  : Fct (ExpContextCat W) (ExpContextCat V)
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := @comp C V W (@exp C HP HE Y X) f s
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g H. rewrite H. reflexivity. Qed.
Next Obligation. exact (@exp_id_comp C HP HE W V _ s). Qed.
Next Obligation. exact (@exp_comp_sub C HP HE W V _ _ _ _ _ s). Qed.

(** Identity context change is compared with the identity functor by
    original identity components, not equality of functor records. *)

(** 恒等上下文变换以原恒等分量与恒等函子比较，而非函子记录相等。 *)

Program Definition ExpContextIdIso (W : @Ob C)
  : ExpContextF (id[W]) ≅N @IdF (ExpContextCat W)
  := (MakeNat {|nt X := @id (ExpContextCat W) X|} {|nat_naturality := _|}; _).
Next Obligation.
  transitivity f.
  - rewrite exp_comp_id_l, comp_id_r. reflexivity.
  - symmetry. exact (@exp_comp_id_r C HP HE W _ _ f).
Qed.
Next Obligation.
  intros X. exists (@id (ExpContextCat W) X). split;
    exact (@exp_comp_id_l C HP HE W X X (@exp_id C HP HE X W)).
Defined.

(** Successive context changes have the same object components and the
    original reassociation equation on arrows. *)

(** 相继上下文变换具有相同对象分量，并在箭头上满足原结合方程。 *)

Program Definition ExpContextCompIso {U V W : @Ob C} (s : Hom V W) (t : Hom U V)
  : ExpContextF (s ∘ t) ≅N (ExpContextF t ∘F ExpContextF s)
  := (MakeNat {|nt X := @id (ExpContextCat U) X|} {|nat_naturality := _|}; _).
Next Obligation.
  rewrite (@exp_comp_id_l C HP HE U _ _ _), (@exp_comp_id_r C HP HE U _ _ _).
  symmetry. exact (@comp_assoc C _ _ _ _ _ _ _).
Qed.
Next Obligation.
  intros X. exists (@id (ExpContextCat U) X). split;
    exact (@exp_comp_id_l C HP HE U X X (@exp_id C HP HE X U)).
Defined.

(** Specified-equal context arrows induce naturally isomorphic functors,
    without equality of their law records. *)

(** 指定相等的上下文箭头诱导自然同构函子，不要求其定律记录相等。 *)

Program Definition ExpContextEqIso {V W : @Ob C} (s t : Hom V W) (H : s ≈ t)
  : ExpContextF s ≅N ExpContextF t
  := (MakeNat {|nt X := @id (ExpContextCat V) X|} {|nat_naturality := _|}; _).
Next Obligation.
  rewrite (@exp_comp_id_l C HP HE V _ _ _), (@exp_comp_id_r C HP HE V _ _ _).
  rewrite H. reflexivity.
Qed.
Next Obligation.
  intros X. exists (@id (ExpContextCat V) X). split;
    exact (@exp_comp_id_l C HP HE V X X (@exp_id C HP HE X V)).
Defined.

(** An invertible context change has actual fullness preimages obtained
    by precomposing with its given inverse. Keep this choice transparent. *)

(** 可逆上下文变换的实际满性原像由预合成所给逆给出，保持此选择透明。 *)

Definition exp_context_full {V W : @Ob C} (s : V ≅ W) : is_full (ExpContextF s.1).
Proof.
  intros X Y f. exists (@comp C W V (@exp C HP HE Y X) f s.2.1).
  change (@comp C V W (@exp C HP HE Y X)
    (@comp C W V (@exp C HP HE Y X) f s.2.1) s.1 ≈ f).
  rewrite comp_assoc, (fst s.2.2), comp_id_r. reflexivity.
Defined.

(** Faithfulness cancels that same supplied context inverse. *)

(** 忠实性消去同一所给上下文逆。 *)

Lemma exp_context_faithful {V W : @Ob C} (s : V ≅ W) : is_faithful (ExpContextF s.1).
Proof.
  intros X Y f g H.
  change (@comp C V W (@exp C HP HE Y X) f s.1 ≈
    @comp C V W (@exp C HP HE Y X) g s.1) in H.
  transitivity (@comp C W V (@exp C HP HE Y X)
    (@comp C V W (@exp C HP HE Y X) f s.1) s.2.1).
  - rewrite comp_assoc, (snd s.2.2), comp_id_r. reflexivity.
  - rewrite H, comp_assoc, (snd s.2.2), comp_id_r. reflexivity.
Qed.

(** Preserve the actual fullness choice in the combined witness. *)

(** 在组合见证中保留实际满性选择。 *)

Definition exp_context_fully_faithful {V W : @Ob C} (s : V ≅ W)
  : is_fully_faithful (ExpContextF s.1)
  := (exp_context_full s, exp_context_faithful s).

End ExpContextCategory.
