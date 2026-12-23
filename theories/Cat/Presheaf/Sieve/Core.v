From Cats Require Export
  Cat.Sieve
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Category Require Export Core.
From Cats Require Export
  Cat.Presheaf.Core
  Cat.Yoneda.
From Cats Require Import
  Cat.Morphism
  Cat.Presheaf.Descent.
From Cats.Set.Category Require Import Lift.
From Cats.Set Require Export
  Subset.

(** * Sieves as Subpresheaves of Representables

    Fix an object [A] of [C]. Membership witnesses belong to carriers,
    while equality compares only the underlying arrows. The value carrier
    universe contains these witnesses. Its equality universe is independent. *)

(** * 作为可表预层子预层的筛

    固定 [C] 的对象 [A]。隶属见证属于载体，指定相等只比较底层箭头。
    值载体宇宙须容纳这些见证；相等宇宙保持独立。 *)

Section SievePresheaves.
Context {C : Cat} {A : C}.

(** Realize a sieve as a presheaf, raised to the chosen value universes. *)

(** 将筛实现为预层，并提升到所选值宇宙。 *)

Program Definition SievePsh@{u p +} (S : Sieve C A)
  : Fct (C^op) SetCat@{u p _ _}
  := MakeFct
    {|fobj X := LiftS (SubsetS (@HomSet C X A) (sieve_member S))
    ; fmap X Y f := MakeFunS_resp
        {|resp_func x := Lift ((lower x).1 ∘ f;
            sieve_precomp S (lower x).1 f (lower x).2)|}
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros [x] [y] [H]. exact (Lift (comp_proper _ _ H _ _ (reflexivity f))).
Qed.
Next Obligation.
  intros f g H [x]. exact (Lift (comp_proper _ _ (reflexivity x.1) _ _ H)).
Qed.
Next Obligation.
  intros [x]. exact (Lift (comp_id_r x.1)).
Qed.
Next Obligation.
  intros [x]. exact (Lift (symmetry (comp_assoc x.1 g f))).
Qed.

(** The inclusion forgets membership and is natural by construction. *)

(** 包含映射忘却隶属见证，并由构造满足自然性。 *)

Program Definition SieveInclusionN@{u p +} (S : Sieve C A)
  : (SievePsh S : Fct (C^op) SetCat@{u p _ _}) ⇒ RaisedEmbedding A
  := MakeNat
    {|nt X := MakeFunS_resp {|resp_func x := Lift (lower x).1|}|}
    {|nat_naturality := _|}.
Next Obligation. intros x y H. exact H. Qed.
Next Obligation. intros x. reflexivity. Qed.

End SievePresheaves.

Notation "'ιSv[' S ']'" := (SieveInclusionN S)
  (at level 0, format "ιSv[ S ]")
  : hom_scope.

(** ** Maps of Sieve Presheaves

    Fix [A] in [C] and compare sieves on [A] via their inclusions. *)

(** ** 筛预层之间的映射

    固定 [C] 的对象 [A]，通过包含映射比较 [A] 上的筛。 *)

Section SieveMaps.
Context {C : Cat} {A : C}.

(** Membership witnesses do not affect equality, so the inclusion is monic. *)

(** 隶属见证不影响相等，因此包含映射是单态射。 *)

Lemma sieve_inclusion_mono@{u p +} (S : Sieve C A)
  : @is_mono (FctCat (C^op) SetCat@{u p _ _}) _ _ ιSv[S].
Proof. intros P α β H X x. exact (H X x). Qed.

(** A containment of sieves induces a map preserving the underlying arrow. *)

(** 筛的包含关系诱导保留底层箭头的映射。 *)

Program Definition SieveMapN@{u p +}
    {S R : Sieve C A}
    (H : ∀ X (f : Hom X A), f ∈Sv S → f ∈Sv R)
  : (SievePsh S : Fct (C^op) SetCat@{u p _ _}) ⇒ SievePsh R
  := MakeNat
    {|nt X := MakeFunS_resp
        {|resp_func x := Lift ((lower x).1; H X (lower x).1 (lower x).2)|}
    |}
    {|nat_naturality := _|}.
Next Obligation. intros x y E. exact E. Qed.
Next Obligation.
  intros x. exact (Lift (reflexivity ((lower x).1 ∘ f))).
Qed.

(** The containment map commutes with both inclusions. *)

(** 包含关系诱导的映射与两侧包含映射交换。 *)

Lemma sieve_map_inclusion@{u p +}
    {S R : Sieve C A}
    (H : ∀ X (f : Hom X A), f ∈Sv S → f ∈Sv R)
  : (ιSv[R] ∘Nv (SieveMapN H :
      (SievePsh S : Fct (C^op) SetCat@{u p _ _}) ⇒ _))
      ≈N ιSv[S].
Proof. intros X x. reflexivity. Qed.

(** Every member arrow determines a factorization of its representable map
    through the sieve. Its carrier is postcomposition by that arrow. *)

(** 每条属于筛的箭头使其可表映射经过该筛分解；载体映射为与该箭头后合成。 *)

Program Definition SieveFactorN@{u p +} {B : C}
    {S : Sieve C A} (f : Hom B A) (H : f ∈Sv S)
  : (RaisedEmbedding B : Fct (C^op) SetCat@{u p _ _}) ⇒ SievePsh S
  := MakeNat
    {|nt X := MakeFunS_resp
        {|resp_func x := Lift (f ∘ lower x; sieve_precomp S f (lower x) H)|}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros [x] [y] [E]. exact (Lift (comp_proper _ _ (reflexivity f) _ _ E)).
Qed.
Next Obligation.
  intros [x]. exact (Lift (symmetry (comp_assoc f x f0))).
Qed.

(** The factorization recovers the representable action after inclusion. *)

(** 分解后接包含映射，恢复可表函子的箭头作用。 *)

Lemma sieve_factor_comm@{u p +} {B : C}
    {S : Sieve C A} (f : Hom B A) (H : f ∈Sv S)
  : (ιSv[S] ∘Nv (SieveFactorN f H :
      (RaisedEmbedding B : Fct (C^op) SetCat@{u p _ _}) ⇒ _))
      ≈N fmap RaisedEmbedding f.
Proof. intros X x. reflexivity. Qed.

(** Restrict the Yoneda map of an element to the sieve. This construction
    applies to every presheaf and keeps the original element computation. *)

(** 将元素的 Yoneda 映射限制到筛；此构造适用于任意预层，并保留原元素的计算。 *)

Program Definition sieve_restrict_resp@{u p +} (S : Sieve C A)
    {P : Fct (C^op) SetCat@{u p _ _}}
  : P A →r Nat_SetS (SievePsh S) P
  := MakeFunS_resp
    {|resp_func x := presheaf_yoneda_inv_resp (X := A) x ∘Nv ιSv[S]|}.
Next Obligation.
  intros x y H X a.
  exact (func_proper (fmap P (lower a).1) x y H).
Qed.

End SieveMaps.

Notation "x '↾Sv[' P ';' S ']'" := (sieve_restrict_resp S (P := P) x)
  (at level 1, left associativity, format "x ↾Sv[ P ;  S ]")
  : hom_scope.

(** Extending a sieve map to a representable is equivalent to finding an
    element with that restriction. This is Yoneda, with retained extensions. *)

(** 将筛映射延拓到可表预层，等价于寻找具有该限制的元素；这是保留延拓数据的
    Yoneda 对应。 *)

Definition sieve_extension_iff@{u p +} {C : Cat} {A : C}
    (S : Sieve C A) {P : Fct (C^op) SetCat@{u p _ _}}
    (h : SievePsh S ⇒ P)
  : (∃ α : RaisedEmbedding A ⇒ P, (α ∘Nv ιSv[S]) ≈N h) ↔
      (∃ x : P A, x↾Sv[P; S] ≈N h).
Proof.
  split.
  - intros [α H]. exists (presheaf_yoneda_resp α).
    intros X a. transitivity (α X (ιSv[S] X a)).
    + exact (presheaf_yoneda_η α X (ιSv[S] X a)).
    + exact (H X a).
  - intros [x H].
    exists (presheaf_yoneda_inv_resp (X := A) x).
    exact H.
Defined.

(** ** Generated Sieves

    A family of arrows into [A] detects equality on the sieve it generates. *)

(** ** 生成筛

    一族以 [A] 为余域的箭头可判定其生成筛上的映射相等。 *)

Section GeneratedSieveMaps.
Context {C : Cat} {A : C} {I : Type} {D : I → C} (g : ∀ i, Hom (D i) A).

(** The retained membership factor is a cover of the sieve presheaf in the
    sense of %\coqref{Cats.Cat.Presheaf.Descent.is presheaf cover}
    {%[is_presheaf_cover]%}%. The generator is its actual sieve member. *)

(** 保留的隶属分解给出筛预层的
    %\coqref{Cats.Cat.Presheaf.Descent.is presheaf cover}
    {%[is_presheaf_cover]%}% 覆盖；生成元就是实际筛成员。 *)

Definition generated_sieve_cover@{u p +}
  : is_presheaf_cover
      (Q := SievePsh (GeneratedSieve D g) :
        Fct (C^op) SetCat@{u p _ _})
      (λ i, Lift (g i; generated_sieve_member g i)).
Proof.
  intros X [[f [i [h E]]]]. exists i, h.
  exact (Lift (symmetry E)).
Defined.

(** Maps from a generated sieve agree exactly when they agree on its
    generating members. Naturality propagates equality to all factors;
    membership witnesses and their possible multiple presentations disappear
    only from the equality comparison. *)

(** 从生成筛出发的映射相等，当且仅当它们在生成元处相等。自然性将相等传播到
    全部因子；隶属见证及其可能的多种表示只在相等比较中被忽略。 *)

Definition generated_sieve_map_eq@{u p +}
    {P : Fct (C^op) SetCat@{u p _ _}}
    (α β : SievePsh (GeneratedSieve D g) ⇒ P)
  : α ≈N β ↔ ∀ i,
      α (D i) (Lift (g i; generated_sieve_member g i))
      ≈S β (D i) (Lift (g i; generated_sieve_member g i))
  := presheaf_cover_map_eq _ generated_sieve_cover α β.

End GeneratedSieveMaps.
