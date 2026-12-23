From Cats Require Export
  Algebra.Group.Subgroup
  Algebra.Ring.Morphism.

#[local]
Open Scope ring_scope.

(** * Unital Subrings

    A subring is an additive subgroup containing the ambient unit
    and closed under products of its own elements. This makes the
    inclusion a unit-preserving ring homomorphism. *)

(** * 含幺子环

    子环是包含原环幺元且对自身元素的乘法封闭的加法子群。
    因而包含映射是保幺环同态。 *)

Minks.Mixin IsMulClosed (R : Ring) (P : R → Type)
  :=
  { subring_one : P 1
  ; subring_mul (x y : R) : P x → P y → P (x ⋅ y)
  }.

(** Fix the additive group of [R] for all subring predicates. *)

(** 在 [R] 的加法群上刻画子环的隶属谓词。 *)

Section Subrings.
Context (R : Ring).
Let A := AbGroupOfHasAbGroup R.

Minks.Struct Subring
  extends Subgroup A
  with  isMulClosed : IsMulClosed [R, member]
  exports IsSubring [member].

#[export]
Instance subring_proper (P : R → Type) `{!IsSubring P}
  : Proper ([≈S] ==> iffT) P
  := subgroup_proper (G := A).

End Subrings.

(** ** The Underlying Ring

    Restrict multiplication to the additive subgroup of [P].
    Equality compares the underlying elements of [R] and ignores
    membership witnesses. *)

(** ** 子环的环结构

    将乘法限制到 [P] 的加法子群上。相等只比较 [R] 中的元素，
    忽略隶属见证。 *)

Section Restriction.
Universes u e l v k.
Context {R : Ring@{u e l}} (P : Subring R).
Let A : Group@{v e k} := GroupOfSubgroup P.

#[program]
Definition RingOfSubring
  : Ring@{v e k}
  := MakeRing A
    {|bop x y := (x.1 ⋅ y.1; subring_mul x.1 y.1 x.2 y.2)
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := (1; subring_one)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    (Group_hasMagma A) (Group_isSemigroup A)
    (Group_hasUnit A) (Group_hasInv A)
    {|comm := _|}
    {|mul_add_l := _
    ; mul_add_r := _
    |}.
Next Obligation.
  intros x y E a b F. apply bop_proper; assumption.
Qed.
Next Obligation. apply assoc. Qed.
Next Obligation. apply unit_l. Qed.
Next Obligation. apply unit_r. Qed.
Next Obligation. apply comm. Qed.
Next Obligation. apply mul_add_l. Qed.
Next Obligation. apply mul_add_r. Qed.

(** The inclusion forgets the membership witness. *)

(** 包含映射遗忘隶属见证。 *)

#[program]
Definition SubringInclusion
  : RingMap RingOfSubring R
  := let i := SubgroupInclusion P in
     MakeRingMap i {|map_bop := _|} {|map_unit := _|}
       {|map_bop := map_bop (f := i)|}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

End Restriction.

(** ** Inverse Images and Images

    A ring homomorphism preserves the unit and multiplication.
    These two laws extend the corresponding additive subgroups
    to subrings. *)

(** ** 原像与像

    环同态保持幺元和乘法。由这两条定律可将原像与像的加法子群
    扩充为子环。 *)

Section Homomorphism.
Context {R S : Ring} (f : RingMap R S).

(** Pull membership back along [f]. *)

(** 沿 [f] 拉回隶属谓词。 *)

#[program]
Definition PreimageSubring (P : Subring S)
  : Subring R
  := SubringOfSubgroup R (PreimageSubgroup (ring_add_map f) P)
    {|subring_one := _
    ; subring_mul := _
    |}.
Next Obligation.
  change (P (f 1%alg)). rewrite (map_unit (f := f)).
  apply subring_one.
Qed.
Next Obligation.
  change (P (f (x ⋅ y))). rewrite (map_bop (f := f)).
  apply subring_mul; assumption.
Qed.

(** Multiply the stored preimages to witness a product in the
    image. The source unit witnesses the target unit. *)

(** 将存储的两个原像相乘，得到像中乘积的原像。
    源环的幺元是目标环幺元的原像。 *)

#[program]
Definition ImageSubring
  : Subring S
  := SubringOfSubgroup S (ImageSubgroup (ring_add_map f))
    {|subring_one := (1; map_unit (f := f))
    ; subring_mul x y u v := (u.1 ⋅ v.1; _)
    |}.
Next Obligation.
  rewrite (map_bop (f := f)), u.2, v.2. reflexivity.
Qed.

(** The factor into the image uses the input as its own witness. *)

(** 到像的分解映射以输入自身作为原像见证。 *)

#[program]
Definition RingToImage
  : RingMap R (RingOfSubring ImageSubring)
  := let g := ToImage (ring_add_map f) in
     MakeRingMap g {|map_bop := _|} {|map_unit := _|}
       {|map_bop := map_bop (f := g)|}.
Next Obligation. exact (map_bop (f := f) x y). Qed.
Next Obligation. exact (map_unit (f := f)). Qed.

End Homomorphism.

Notation "'im[' f ']'"
  := (RingOfSubring (ImageSubring f))
  (at level 0, format "im[ f ]")
  : ring_scope.
