From Stdlib Require Import Lists.List.
From Cats.Set.Category Require Export Word.
From Cats Require Export Cat.Product.Indexed.
From Cats Require Import
  Cat.Induced
  Cat.Monad.Kleisli.
From Cats.Set.Category Require Import Core.
From Cats.Set Require Import Constant.
From Cats.Set Require Export Finite.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope monad_scope.

(** * Finite Arities

    For a monad on setoids, restrict the opposite Kleisli category
    to finite sets of variables. An arrow from [m] to [n] assigns
    an expression in [m] variables to each of [n] outputs. *)

(** * 有限元数

    给定广集范畴上的单子，将 Kleisli 范畴的对偶限制到有限变量集。
    从 [m] 到 [n] 的态射为每个输出指定一个含 [m] 个变量的表达式。 *)

Section FiniteArities.
Context (M : Monad SetCat).

Definition ArityTheory
  : Cat
  := InducedCat (C := (KleisliCat M)^op) nat FinS.

(** The projection selects one variable. A tuple returns the
    unique output of the chosen component at each index. *)

(** 投影选出一个变量。元组在每个指标处取对应分量的唯一输出。 *)

Context (n : nat).

Definition arity_proj (i : Fin n)
  : Hom[ArityTheory] n 1%nat
  := const[FinS 1] (η[M] (FinS n) i).

#[program]
Definition arity_tuple {m : nat}
    (a : Fin n → Hom[ArityTheory] m 1%nat)
  : Hom[ArityTheory] m n
  := MakeFunS_resp {|resp_func (i : FinS n) := a i fin_first|}.
Next Obligation. intros x y E. destruct E. reflexivity. Qed.

Lemma arity_proj_comp {m : nat} (g : Hom[ArityTheory] m n)
    (i : Fin n) (j : Fin 1)
  : (arity_proj i ∘ g) j ≈S g i.
Proof.
  exact (kleisli_extend_pure M
    (X := FinS n) (Y := FinS m) g i).
Qed.

(** The unit law computes each projection. Pointwise equality
    then gives uniqueness, including the empty power. *)

(** 单位律给出各个投影的计算式。由逐点相等得到唯一性，
    对空幂也成立。 *)

Let D := DiscreteF (C := ArityTheory) (λ _ : Fin n, 1%nat).

#[program]
Definition ArityTheoryPower
  : HasLimit ArityTheory D
  :=
  {|Lim := n
  ; limit_cone := @DiscreteCone ArityTheory (Fin n) D n arity_proj
  |}.
Next Obligation.
  intros m μ. exists (arity_tuple (λ i, μ i)).
  refine {|this := _; that := _|}.
  - intros i [[]|j]; [apply arity_proj_comp | destruct j].
  - intros g H i. transitivity ((arity_proj i ∘ g) fin_first).
    + symmetry. apply arity_proj_comp.
    + exact (H i fin_first).
Defined.

End FiniteArities.

(** * The Lawvere Theory of Monoids

    The free monoid adjunction gives the word monad. A substitution
    extends uniquely to a monoid map, and the counit formula
    identifies this map with Kleisli extension. *)

(** * 幺半群的 Lawvere 理论

    自由幺半群伴随给出词单子。代入唯一延拓为幺半群同态，
    由余单位公式可知这个同态就是 Kleisli 延拓。 *)

Section Words.
Universe u.
Let C := SetCat@{u u _ _}.

Definition WordMonad
  : Monad C
  := AdjMonad FreeMonoidAdj.

Context {X Y : C} (f : X →r FreeMonoid Y).

Definition word_bind
  : MonoidMap (FreeMonoid X) (FreeMonoid Y)
  := extend_letters X (FreeMonoid Y) f.

Lemma word_bind_kleisli (x : FreeMonoid X)
  : word_bind x ≈S kleisli_extend WordMonad f x.
Proof.
  exact (unadjunct_counit FreeMonoidAdj
    (X := X) (Y := FreeMonoid Y) f x).
Qed.

End Words.

(** Projections are singleton words. In the composite, replace
    each letter in an output of [g] by the word assigned by [f]. *)

(** 投影是单字词。复合时，把 [g] 各输出中的每个字母替换成
    [f] 指定的词。 *)

Definition MonoidTheory
  : Cat
  := ArityTheory WordMonad.

Lemma monoid_theory_proj {n : nat} (i : Fin n) (j : Fin 1)
  : arity_proj WordMonad n i j ≈S letter_resp (FinS n) i.
Proof. reflexivity. Qed.

Lemma monoid_theory_comp {m n p : nat}
    (f : Hom[MonoidTheory] m n) (g : Hom[MonoidTheory] n p)
    (i : Fin p)
  : (g ∘ f) i ≈S word_bind f (g i).
Proof. symmetry. exact (word_bind_kleisli f (g i)). Qed.

(** ** List Substitution

    First fold a list into an arbitrary monoid. Concatenation
    becomes multiplication, in the order of the two inputs. *)

(** ** 列表代入

    先将列表折叠到任意幺半群中。拼接对应按输入顺序相乘。 *)

Section Lists.
Context {X : Type} {M : Monoid} (f : X → M).

Fixpoint fold_monoid (xs : list X)
  : M
  := match xs with
     | nil => 1
     | cons x ys => f x ⋅ fold_monoid ys
     end.

Lemma fold_monoid_app (xs ys : list X)
  : fold_monoid (xs ++ ys) ≈S fold_monoid xs ⋅ fold_monoid ys.
Proof.
  induction xs as [|x xs IH].
  - symmetry. apply unit_l.
  - cbn [app fold_monoid]. rewrite assoc, IH. reflexivity.
Qed.
End Lists.

(** If a homomorphism sends each letter to the value of its
    replacement list, it takes a fold to the substituted fold. *)

(** 若同态将每个字母映到对应替换列表的值，它就将任意列表的折叠
    映到代入后的折叠。 *)

Lemma fold_monoid_bind {X Y : Type} {M N : Monoid}
    (f : X → M) (g : Y → N) (h : MonoidMap M N)
    (k : X → list Y) (H : ∀ x, h (f x) ≈S fold_monoid g (k x))
    (xs : list X)
  : h (fold_monoid f xs) ≈S fold_monoid g (flat_map k xs).
Proof.
  induction xs as [|x xs IH].
  - exact (map_unit (f := h)).
  - cbn [flat_map fold_monoid].
    rewrite fold_monoid_app, (map_bop (f := h)), IH, H.
    reflexivity.
Qed.

Lemma fold_monoid_map {X Y : Type} {M : Monoid}
    (f : Y → M) (g : X → Y) (xs : list X)
  : fold_monoid f (map g xs) ≈S fold_monoid (λ x, f (g x)) xs.
Proof.
  induction xs as [|x xs IH].
  - reflexivity.
  - cbn [map fold_monoid]. rewrite IH. reflexivity.
Qed.

(** Choose list representatives for the replacement words.
    The assignment itself must respect the alphabet equality. *)

(** 为替换词选择列表代表。赋值本身须保持字母表的指定相等。 *)

Section Substitution.
Universe u.
Definition list_word (A : SetC@{u u})
  : list A → FreeMonoid A
  := fold_monoid (letter_resp A).

Context {X Y : SetC@{u u}} (f : X →r FreeMonoid Y).

Lemma word_bind_list (g : X → list Y)
    (H : ∀ x, f x ≈S list_word Y (g x)) (xs : list X)
  : word_bind f (list_word X xs)
    ≈S list_word Y (flat_map g xs).
Proof.
  refine (fold_monoid_bind (letter_resp X) (letter_resp Y)
    (word_bind f) g _ xs).
  intro x. transitivity (f x).
  - exact (extend_letters_β X (FreeMonoid Y) f x).
  - exact (H x).
Qed.
End Substitution.

(** ** Singleton and Concatenation

    The unit inserts one letter. Multiplication substitutes each
    word for itself, hence concatenates the list of lists. *)

(** ** 单字词与拼接

    单位插入单个字母。乘法把每个词代入为自身，从而拼接各个列表。 *)

Section Flatten.
Universe u.
Context (X : SetC@{u u}).

Lemma word_monad_unit (x : X)
  : η[WordMonad] X x ≈S letter_resp X x.
Proof. reflexivity. Qed.

Lemma word_monad_mul (w : FreeMonoid (FreeMonoid X))
  : μ[WordMonad] X w ≈S word_bind (Y := X) id_resp w.
Proof. reflexivity. Qed.

Lemma word_monad_concat (xss : list (list X))
  : μ[WordMonad] X
      (list_word (FreeMonoid X) (map (list_word X) xss))
    ≈S list_word X (concat xss).
Proof.
  rewrite word_monad_mul. unfold list_word. rewrite fold_monoid_map.
  assert (E : concat xss = flat_map (λ xs, xs) xss).
  { rewrite flat_map_concat_map, map_id. reflexivity. }
  rewrite E.
  refine (fold_monoid_bind
    (λ xs, letter_resp (FreeMonoid X) (list_word X xs))
    (letter_resp X) (word_bind (Y := X) id_resp)
    (λ xs, xs) _ xss).
  intro xs.
  exact (extend_letters_β (FreeMonoid X) (FreeMonoid X)
    id_resp (list_word X xs)).
Qed.
End Flatten.
