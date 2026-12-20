From Cats Require Export
  Algebra.Monoid.Presentation.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Instance.Set.Core
  Instance.Set.Hom.

#[local]
Open Scope algebra_scope.

(** * Actions and Equivariant Maps

    An action on an object of [C] is a functor out of [B(M)].
    Taking [C] opposite gives the right action convention. *)

(** * 作用与等变映射

    在 [C] 的对象上的作用是从 [B(M)] 出发的函子。
    取 [C] 的反范畴便得到右作用约定。 *)

Section Actions.
Context {M : Monoid} {C : Cat}.

(** A representation by endomorphisms acts through their inclusion. *)

(** 自态射表示通过自态射的嵌入给出作用。 *)

Definition ActionOfMapF {X : C}
    (a : MonoidMap M (EndMonoid C X))
  : Fct B(M) C
  := EndMonoidInclusionF C X ∘F MonoidMapF a.

Definition act (F : Fct B(M) C) (m : M)
  : Hom (F tt) (F tt)
  := fmap F (X := tt) (Y := tt) m.

#[global]
Instance act_proper (F : Fct B(M) C)
  : Proper ([≈S] ==> ≈[F tt,F tt]) (act F).
Proof. intros m n E. unfold act. now apply fmap_proper. Qed.

Lemma act_unit (F : Fct B(M) C)
  : act F 1 ≈ id.
Proof. exact (fmap_id (IsFct := isFct F) (X := tt)). Qed.

Lemma act_mul (F : Fct B(M) C) (m n : M)
  : act F (m ⋅ n) ≈ act F m ∘ act F n.
Proof.
  exact (fmap_comp (IsFct := isFct F)
    (X := tt) (Y := tt) (Z := tt) m n).
Qed.

(** Reading the functor on loops recovers the representation. *)

(** 读出函子对环路的作用即可恢复表示。 *)

#[program]
Definition action_map (F : Fct B(M) C)
  : MonoidMap M (EndMonoid C (F tt))
  := @MakeMonoidMap _ _ (MakeFunS_resp {|resp_func := act F|})
    {|map_mul := act_mul F|} {|map_one := act_unit F|}.

(** Equivariance is the naturality square at the unique object. *)

(** 等变性就是唯一对象处的自然性方块。 *)

Context {F G : Fct B(M) C}.

Definition is_equivariant (f : Hom (F tt) (G tt))
  := ∀ m : M, f ∘ act F m ≈ act G m ∘ f.

(** Commuting with two actions implies commuting with their product. *)

(** 与两个元素的作用交换，就与其乘积的作用交换。 *)

Lemma equivariant_mul {f : Hom (F tt) (G tt)}
    {m n : M}
    (H : f ∘ act F m ≈ act G m ∘ f)
    (K : f ∘ act F n ≈ act G n ∘ f)
  : f ∘ act F (m ⋅ n) ≈ act G (m ⋅ n) ∘ f.
Proof.
  rewrite !act_mul, <- comp_assoc, H, !comp_assoc, K. reflexivity.
Qed.

Definition nat_equivariant (α : F ⇒ G)
  : is_equivariant (α tt)
  := λ m, nat_naturality α (X := tt) (Y := tt) m.

#[program]
Definition EquivariantN
    {f : Hom (F tt) (G tt)}
    (H : is_equivariant f)
  : F ⇒ G
  := MakeNat {|nt 'tt := f|} {|nat_naturality := _|}.
Next Obligation. destruct X, Y. apply H. Qed.

Lemma equivariant_ext (α β : F ⇒ G)
    (E : α tt ≈ β tt)
  : α ≈N β.
Proof. intros []. exact E. Qed.

End Actions.

(** The comparison fixes the unique component. It identifies the
    original action with the one built from its endomorphisms. *)

(** 比较在唯一分量处取恒等，联系原作用与从其自态射重建的作用。 *)

Definition action_roundtrip_iso
    {M : Monoid} {C : Cat} (F : Fct B(M) C)
  : ActionOfMapF (action_map F) ≅N F.
Proof.
  unshelve eexists (EquivariantN (F := ActionOfMapF (action_map F))
    (G := F) (f := id[F tt]) _).
  - intro m. rewrite comp_id_l, comp_id_r. reflexivity.
  - intros []. exists id. split; apply comp_id_l.
Defined.

(** ** Testing on Generators

    A generating family supplies induction by left multiplication.
    Checking the naturality square on this family suffices. *)

(** ** 在生成元上检验

    生成族给出按左乘归纳的原理，只需在这族元素上检验自然性方块。 *)

Section Generators.
Context {A : SetC} {M : Monoid} {C : Cat}
  {F G : Fct B(M) C}
  (i : A →r M) (f : Hom (F tt) (G tt)).

Lemma equivariant_generators
    (ind : ∀ P : M → Type, P 1
      → (∀ (a : A) w, P w → P (i a ⋅ w)) → ∀ w, P w)
  : is_equivariant (F := F) (G := G) f
    ↔ ∀ a, f ∘ act F (i a) ≈ act G (i a) ∘ f.
Proof.
  split; [exact (λ H a, H (i a)) |].
  intro H. unfold is_equivariant. apply ind.
  - rewrite !act_unit, comp_id_l, comp_id_r. reflexivity.
  - intros a w IH. exact (equivariant_mul (H a) IH).
Qed.

End Generators.

(** * The Left Regular Action

    An action is a set-valued functor on the single-object category.
    The regular action is the existing covariant hom functor
    [Hom(tt,-)]; its unit and composition laws are inherited rather
    than proved again. *)

(** * 左正则作用

    作用是单对象范畴上的集合值函子。正则作用直接使用已有的协变 Hom 函子
    [Hom(tt,-)]，继承其单位律与复合律，不再重复证明。 *)

Definition RegularActionF (M : Monoid)
  : Fct B(M) SetCat
  := @ℎ1F B(M) tt.

(** The action of an element is left multiplication. *)

(** 元素的作用就是左乘。 *)

Lemma regular_action_mul {M : Monoid} (x y : M)
  : act (RegularActionF M) x y ≈S x ⋅ y.
Proof. reflexivity. Qed.

(** The regular action is faithful: evaluation at the unit recovers an
    element up to its specified equality. *)

(** 正则作用是忠实的：在单位元处求值即在指定相等下恢复原元素。 *)

Definition regular_action_faithful (M : Monoid)
  : is_faithful (RegularActionF M).
Proof.
  intros [] [] x y H. specialize (H (1 : M)).
  change ((x : M) ⋅ 1 ≈S (y : M) ⋅ 1) in H.
  rewrite !mul_unit_r in H. exact H.
Defined.
