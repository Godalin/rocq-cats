From Cats Require Export
  Cat.Coproduct.Pointwise
  Cat.Monoidal.Coherence
  Cat.Monoidal.Monoid.
From Cats Require Import
  Cat.Isomorphism
  Cat.Comma.Structured.

Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * Free Monoid Objects

    Take the coproduct of finite tensor powers. Only this sum and its
    indicated tensor images are needed. In particular, composition of
    endofunctors need not preserve arbitrary colimits in both arguments. *)

(** * 自由幺半群对象

    取有限张量幂的余积。只需要这一余积及其指定的张量像，特别是不要求
    自函子复合在两个参数上都保持任意余极限。 *)

(** Right-associated words, including a final unit at length zero. *)

(** 右结合的词，长度为零时取单位。 *)

Fixpoint TensorPower {C : Cat} `{MC : !HasMonoidal C} (X : C) (n : nat)
  : C
  := match n with
     | O => 𝐈
     | S k => X ⊗ TensorPower X k
     end.

(** Fix a sum of powers. Prepending a letter uses the left tensor
    image. Concatenation uses the right image; its two iterated
    images are used only to check equations. *)

(** 固定张量幂的余积。左侧添加字母使用左张量像，连接使用右张量像；
    两个迭代像仅用于检验等式。 *)

Minks.Mixin HasWordSum {C : Cat} `{MC : !HasMonoidal C} (X : C)
  :=
  { words : C
  ; word_inj (n : nat) : Hom (TensorPower X n) words
  ; word_sum : is_sum (P := TensorPower X) word_inj
  ; word_sum_l : is_sum (P := λ n, X ⊗ TensorPower X n)
      (λ n, (id[X] ⊗ word_inj n)%hom)
  ; word_sum_r : is_sum (P := λ n, TensorPower X n ⊗ words)
      (λ n, (word_inj n ⊗ id[words])%hom)
  ; word_sum_lr : is_sum (P := λ n, (X ⊗ TensorPower X n) ⊗ words)
      (λ n, ((id[X] ⊗ word_inj n) ⊗ id[words])%hom)
  ; word_sum_rr : is_sum (P := λ n, (TensorPower X n ⊗ words) ⊗ words)
      (λ n, ((word_inj n ⊗ id[words]) ⊗ id[words])%hom)
  }.

Arguments words {_ _} _ {_}.
Arguments word_inj {_ _} _ {_} _.
Arguments word_sum {_ _} _ {_}.
Arguments word_sum_l {_ _} _ {_}.
Arguments word_sum_r {_ _} _ {_}.
Arguments word_sum_lr {_ _} _ {_}.
Arguments word_sum_rr {_ _} _ {_}.

(** A useful sufficient condition takes an ordinary countable coproduct.
    Only the generator and the resulting sum need preservation.
    Keep the comparison universe [s] of the sum explicit so that
    the natural number index does not minimize it to [Set]. *)

(** 一个方便的充分条件从通常的可数余积出发。只须生成元和所得的余积
    满足相应的保持性。显式保留余积的比较宇宙 [s]，避免自然数指标
    将它最小化为 [Set]。 *)

Definition preserves_sums {C D : Cat} (F : Fct C D)
  := ∀ (P : nat → C) (W : C) (i : ∀ n, Hom (P n) W),
    is_sum (P := P) i →
    is_sum (P := λ n, F (P n)) (W := F W) (λ n, fmap F (i n)).

Definition WordsOfCoproduct@{s +} {C : Cat}
    `{MC : !HasMonoidal C}
    (X : C) `{HC : !HasColimit C (DiscreteF (TensorPower X))}
    (L : preserves_sums (AtLF tensorF X))
    (R : preserves_sums (AtRF tensorF ∐[TensorPower X]))
  : HasWordSum@{s _ _ _ _ _ _ _} X.
Proof.
  pose (S := indexed_sum (TensorPower X)).
  refine {|words := ∐[TensorPower X]
          ; word_inj := ι∐[TensorPower X]
          ; word_sum := S
          ; word_sum_l := L _ _ _ S
          ; word_sum_r := R _ _ _ S
          ; word_sum_lr := R _ _ _ (L _ _ _ S)
          ; word_sum_rr := R _ _ _ (R _ _ _ S)
          |}.
Defined.

(** ** Concatenation

    Recurse on the length of the first word. The empty word acts by
    the left unitor and a successor adds one letter after reassociation. *)

(** ** 词的连接

    对第一个词的长度递归。空词按左单位子作用，后继在重结合后添加一个字母。 *)

Section Concatenation.
Context {C : Cat} `{MC : !HasMonoidal C} (X : C)
  `{HS : !HasWordSum X}.
Let W := words X.
Let i := word_inj X.
Let nilW : Hom 𝐈 W := i O.

Definition word_cons : Hom (X ⊗ W) W
  := (word_sum_l X W (λ n, i (S n))).1.

Lemma word_cons_β (n : nat)
  : word_cons ∘ (id ⊗ i n) ≈ i (S n).
Proof. exact (this (word_sum_l X W (λ k, i (S k))).2 n). Qed.

Fixpoint word_prefix (n : nat) : Hom (TensorPower X n ⊗ W) W
  := match n with
     | O => λ[W]
     | S k =>
         word_cons ∘ (id ⊗ word_prefix k) ∘ α[X; TensorPower X k; W]
     end.

Definition word_mul : Hom (W ⊗ W) W
  := (word_sum_r X W word_prefix).1.

Lemma word_mul_β (n : nat)
  : word_mul ∘ (i n ⊗ id) ≈ word_prefix n.
Proof. exact (this (word_sum_r X W word_prefix).2 n). Qed.

Lemma word_mul_cons
  : word_mul ∘ (word_cons ⊗ id)
    ≈ word_cons ∘ (id ⊗ word_mul) ∘ α[X; W; W].
Proof.
  apply (sum_ext (word_sum_lr X)). intro n. cbv beta.
  fold W i. rewrite !comp_assoc, <- tensor_map_comp, comp_id_l.
  transitivity (word_mul ∘ (i (S n) ⊗ id)).
  - apply comp_proper; [reflexivity |]. apply tensor_map_proper;
      [apply word_cons_β | reflexivity].
  - rewrite word_mul_β, tensor_map_assoc.
    rewrite <- (comp_assoc (id[X] ⊗ word_mul)%hom),
      <- tensor_map_comp, comp_id_l.
    cbn [word_prefix]. rewrite <- comp_assoc.
    apply comp_proper; [| reflexivity].
    apply comp_proper; [reflexivity |].
    apply tensor_map_proper; [reflexivity |].
    symmetry. apply word_mul_β.
Qed.

(** The empty suffix leaves each finite word unchanged. *)

(** 后接空词保持每个有限词不变。 *)

Lemma word_prefix_nil (n : nat)
  : word_prefix n ∘ (id ⊗ nilW) ≈ i n ∘ ρ[TensorPower X n].
Proof.
  induction n as [|n IH]; cbn [word_prefix TensorPower].
  - transitivity (nilW ∘ λ[𝐈]); [apply tensor_map_unitor_l |].
    apply comp_proper; [reflexivity | apply tensor_unit_coincide].
  - rewrite <- (tensor_map_id X (TensorPower X n)),
      !comp_assoc, tensor_map_assoc,
      <- (comp_assoc (id[X] ⊗ word_prefix n)%hom),
      <- tensor_map_comp, comp_id_l.
    rewrite IH, <- tensor_unitor_r_tensor, <- (word_cons_β n).
    etransitivity; [| symmetry; apply comp_assoc].
    apply comp_proper; [reflexivity |].
    etransitivity; [| apply comp_assoc].
    apply comp_proper; [apply tensor_id_l_comp | reflexivity].
Qed.

Lemma word_mul_nil : word_mul ∘ (id ⊗ nilW) ≈ ρ[W].
Proof.
  symmetry. rewrite <- (comp_id_l ρ[W]).
  apply (snd (iso_move_r (tensor_unitor_r W) _ _)). symmetry.
  apply (sum_ext (word_sum X)). intro n. fold W i.
  apply (iso_cancel_r (tensor_unitor_r (TensorPower X n))).
  rewrite !comp_assoc, <- tensor_map_unitor_r. fold W.
  rewrite ?comp_assoc, <- (comp_assoc ρ⁻¹[W]),
    (fst (tensor_unitor_r W).2.2), comp_id_l.
  rewrite comp_id_l, <- tensor_map_comp, comp_id_l, comp_id_r,
    tensor_map_unitor_r.
  transitivity (word_prefix n ∘ (id ⊗ nilW)).
  - rewrite <- word_mul_β. fold W. rewrite comp_assoc, <- tensor_map_comp,
      comp_id_r, comp_id_l. reflexivity.
  - apply word_prefix_nil.
Qed.

(** Concatenating a fixed prefix commutes with appending a suffix.
    The successor case is precisely the associator pentagon. *)

(** 连接固定前缀与追加后缀相容。后继情形正好使用结合子的五边形律。 *)

Lemma word_prefix_assoc (n : nat)
  : word_mul ∘ (word_prefix n ⊗ id)
    ≈ word_prefix n ∘ (id ⊗ word_mul) ∘ α[TensorPower X n; W; W].
Proof.
  induction n as [|n IH]; cbn [word_prefix TensorPower].
  - rewrite tensor_map_unitor_l, comp_assoc, tensor_unitor_l_tensor.
    reflexivity.
  - rewrite !tensor_id_r_comp, <- !comp_assoc, word_mul_cons. fold W.
    rewrite !comp_assoc, <- (comp_assoc α[X; W; W]), tensor_map_assoc,
      comp_assoc.
    rewrite <- (comp_assoc (id[X] ⊗ word_mul)%hom),
      <- tensor_id_l_comp, IH, !tensor_id_l_comp, !comp_assoc.
    rewrite <- tensor_pentagon, <- (tensor_map_id X (TensorPower X n)).
    rewrite <- (comp_assoc α[X; TensorPower X n; W]),
      tensor_map_assoc, comp_assoc.
    reflexivity.
Qed.

Lemma word_mul_assoc
  : word_mul ∘ (word_mul ⊗ id) ≈ word_mul ∘ (id ⊗ word_mul) ∘ α[W; W; W].
Proof.
  apply (sum_ext (word_sum_rr X)). intro n. cbv beta. fold W i.
  rewrite !comp_assoc, <- tensor_id_r_comp. fold W i.
  transitivity (word_mul ∘ (word_prefix n ⊗ id)).
  { apply comp_proper; [reflexivity |].
    apply tensor_map_proper; [apply word_mul_β | reflexivity]. }
  rewrite word_prefix_assoc, tensor_map_assoc.
  rewrite <- (comp_assoc (id[W] ⊗ word_mul)%hom),
    <- tensor_map_comp, comp_id_l, tensor_map_id, comp_id_r.
  rewrite <- word_mul_β. fold W. rewrite !comp_assoc.
  apply comp_proper; [reflexivity |].
  etransitivity; [symmetry; apply comp_assoc |].
  apply comp_proper; [| reflexivity].
  rewrite <- tensor_map_comp, comp_id_l, comp_id_r. reflexivity.
Qed.

(** The length-zero injection and concatenation form a monoid. *)

(** 长度为零的注入和词连接组成幺半群。 *)

Definition FreeMonoidObj : MonoidObj C
  := MakeMonoidObj W
    {|monoid_obj_unit := nilW
    ; monoid_obj_mul := word_mul
    ; isMonoidObj :=
       {|monoid_obj_unit_l := word_mul_β O
       ; monoid_obj_unit_r := word_mul_nil
       ; monoid_obj_assoc := word_mul_assoc
       |}
    |}.

(** Insert one letter, accounting for the trailing unit. *)

(** 插入一个字母，计入末尾的单位。 *)

Let oneW : Hom (X ⊗ 𝐈) W := i 1.
Definition word_single : Hom X W := oneW ∘ ρ⁻¹[X].

Lemma word_single_mul
  : word_mul ∘ (word_single ⊗ id) ≈ word_cons.
Proof.
  unfold word_single. cbn [TensorPower].
  rewrite tensor_id_r_comp, <- comp_assoc.
  transitivity (word_prefix 1 ∘ (ρ⁻¹[X] ⊗ id)).
  - apply comp_proper; [exact (word_mul_β 1) | reflexivity].
  - cbn [word_prefix TensorPower].
    rewrite (comp_assoc word_cons), tensor_map_triangle, comp_assoc,
      <- tensor_map_comp, (snd (tensor_unitor_r X).2.2),
      comp_id_l, tensor_map_id, comp_id_r.
    reflexivity.
Qed.

End Concatenation.

(** ** Interpreting Words

    A generator map into a monoid evaluates each finite power by
    iterated multiplication. Copairing gives the interpreter on words. *)

(** ** 词的解释

    给定从生成元到幺半群的映射，用迭代乘法解释每个有限幂。
    余配对给出词上的解释。 *)

Section Interpretation.
Context {C : Cat} `{MC : !HasMonoidal C} {X : C}
  `{HS : !HasWordSum X} (A : MonoidObj C) (f : Hom X A).
Let W := words X.
Let i := word_inj X.

Fixpoint word_eval (n : nat) : Hom (TensorPower X n) A
  := match n with
     | O => e[A]
     | S k => m[A] ∘ (f ⊗ word_eval k)
     end.

Definition word_fold : Hom W A := (word_sum X A word_eval).1.

Lemma word_fold_β (n : nat) : word_fold ∘ i n ≈ word_eval n.
Proof. exact (this (word_sum X A word_eval).2 n). Qed.

Local Opaque word_fold word_mul word_cons.

Lemma word_fold_single : word_fold ∘ word_single X ≈ f.
Proof.
  unfold word_single. etransitivity; [symmetry; apply comp_assoc |].
  transitivity (word_eval 1 ∘ ρ⁻¹[X]).
  - apply comp_proper; [exact (word_fold_β 1) | reflexivity].
  - cbn [word_eval TensorPower].
    symmetry. apply (fst (iso_move_r (tensor_unitor_r X) f _)).
    rewrite <- tensor_map_unitor_r, <- (monoid_obj_unit_r (isMonoidObj A)),
      comp_assoc, <- tensor_map_comp, comp_id_l, comp_id_r.
    reflexivity.
Qed.

Lemma word_fold_cons
  : word_fold ∘ word_cons X ≈ m[A] ∘ (f ⊗ word_fold).
Proof.
  apply (sum_ext (word_sum_l X)). intro n. cbv beta. fold W i.
  rewrite !comp_assoc, <- tensor_map_comp, comp_id_r.
  transitivity (word_fold ∘ i (S n)).
  - apply comp_proper; [reflexivity | exact (word_cons_β X n)].
  - rewrite word_fold_β. cbn [word_eval TensorPower].
    apply comp_proper; [reflexivity |].
    apply tensor_map_proper; [reflexivity | symmetry; apply word_fold_β].
Qed.

Lemma word_eval_prefix (n : nat)
  : word_fold ∘ word_prefix X n ≈ m[A] ∘ (word_eval n ⊗ word_fold).
Proof.
  induction n as [|n IH]; cbn [word_prefix word_eval TensorPower].
  - transitivity (λ[A] ∘ (id ⊗ word_fold)).
    { symmetry. apply tensor_map_unitor_l. }
    rewrite <- (monoid_obj_unit_l (isMonoidObj A)), comp_assoc,
      <- tensor_map_comp, comp_id_r, comp_id_l. reflexivity.
  - fold W. pose proof word_fold_cons as E. fold W in E, IH.
    rewrite <- !comp_assoc, E, !comp_assoc.
    rewrite <- (comp_assoc (f ⊗ word_fold)%hom), <- tensor_map_comp,
      comp_id_r, IH.
    transitivity (m[A] ∘ (id ⊗ m[A]) ∘ α[A; A; A]
      ∘ ((f ⊗ word_eval n) ⊗ word_fold)).
    + rewrite !comp_assoc, tensor_map_assoc,
        <- (comp_assoc (id[A] ⊗ m[A])%hom), <- tensor_map_comp, comp_id_l.
      reflexivity.
    + rewrite <- (monoid_obj_assoc (isMonoidObj A)), comp_assoc,
        <- tensor_map_comp, comp_id_l. reflexivity.
Qed.

Lemma word_fold_hom
  : is_monoid_hom (FreeMonoidObj X) A word_fold.
Proof.
  split; [exact (word_fold_β O) |].
  change (word_fold ∘ word_mul X ≈ m[A] ∘ (word_fold ⊗ word_fold)).
  apply (sum_ext (word_sum_r X)). intro n. cbv beta. fold W i.
  rewrite !comp_assoc, <- tensor_map_comp, comp_id_r.
  transitivity (word_fold ∘ word_prefix X n).
  - apply comp_proper; [reflexivity | apply word_mul_β].
  - rewrite word_eval_prefix. apply comp_proper; [reflexivity |].
    apply tensor_map_proper; [symmetry; apply word_fold_β | reflexivity].
Qed.

Lemma word_fold_unique (g : Hom W A)
    (Hg : is_monoid_hom (FreeMonoidObj X) A g)
    (H : g ∘ word_single X ≈ f)
  : g ≈ word_fold.
Proof.
  destruct Hg as [Hu Hm].
  change (g ∘ word_mul X ≈ m[A] ∘ (g ⊗ g)) in Hm.
  apply (sum_ext (word_sum X)). intro n. fold W i. rewrite word_fold_β.
  induction n as [|n IH]; [exact Hu |].
  transitivity (g ∘ (word_cons X ∘ (id ⊗ i n))).
  - apply comp_proper; [reflexivity | symmetry; exact (word_cons_β X n)].
  - cbn [word_eval TensorPower].
    pose proof (word_single_mul X) as E. fold W in E, Hm, H.
    rewrite <- E. fold W.
    rewrite <- !comp_assoc, Hm, !comp_assoc, <- !tensor_map_comp,
      !comp_id_l, comp_id_r, H, IH. reflexivity.
Qed.

(** The universal arrow retains the interpreter as executable data. *)

(** 泛箭头保留可计算的解释器。 *)

Definition FreeMonoidHom : MonoidHomS (FreeMonoidObj X) A
  := (word_fold; word_fold_hom).

End Interpretation.

Definition free_monoid_universal {C : Cat} `{MC : !HasMonoidal C}
    (X : C) `{HS : !HasWordSum X}
  : is_universal_arrow (MonoidObjForgetF C) (A := FreeMonoidObj X)
      (word_single X).
Proof.
  intros A f. exists (FreeMonoidHom A f).
  refine {|this := _; that := _|}.
  { exact (word_fold_single A f). }
  intros g H. exact (word_fold_unique A f g.1 g.2 H).
Defined.

(** Transfer the universal property to any presentation of the same
    homomorphisms. Uniqueness compares only the underlying maps. *)

(** 将泛性质转移至同态的任一等价表述。唯一性只比较底层映射。 *)

Definition word_extension {C : Cat} `{MC : !HasMonoidal C}
    {X : C} `{HS : !HasWordSum X} (A : MonoidObj C)
    (P : Hom (words X) A → Type)
    (HP : ∀ g, P g ↔ is_monoid_hom (FreeMonoidObj X) A g)
    (f : Hom X A)
  : ∃ g : Hom (words X) A, is_unique (λ g, P g ∧ g ∘ word_single X ≈ f) g.
Proof.
  exists (word_fold A f). refine {|this := _; that := _|}.
  - split; [apply (snd (HP _)); apply word_fold_hom | apply word_fold_single].
  - intros g [Hg E]. exact (word_fold_unique A f g (fst (HP g) Hg) E).
Defined.
