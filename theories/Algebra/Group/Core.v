From Cats Require Export
  Algebra.Monoid.Core.

#[local]
Open Scope algebra_scope.

(** * Groups on Sets

    A group extends a selected monoid by computational inverses.
    Their respectfulness and coherence are
    derived from uniqueness, not stored. *)

(** * 广集上的群

    群为选定幺半群增加可计算的逆，
    逆的保相等性与相干性由唯一性导出而不另存。 *)

(** A specified operation inverts the selected
    multiplication and unit. *)

(** 指定运算给出选定乘法和单位元上的逆。 *)

Minks.Mixin IsInv (S : SetC) (i : S → S)
  extends HasUnit S
  :=
  { inv_l x : bop (i x) x ≈S bop_unit
  ; inv_r x : bop x (i x) ≈S bop_unit
  }.

(** Choose an inverse and its laws on the same
    multiplication and unit. *)

(** 在同一乘法和单位元上选取逆及其定律。 *)

Minks.Mixin HasInv (S : SetC)
  extends HasUnit S
  :=
  { inv : S → S
  ; isInv :: @IsInv S inv hasMagma hasUnit
  }.

Arguments inv_l {_ _ _ _ _} _.
Arguments inv_r {_ _ _ _ _} _.

(** Store one setoid with its multiplication,
    associativity, unit and inverse. *)

(** 将一份广集及其乘法、结合律、单位元和逆元平铺保存。 *)

Minks.Struct Group@{u p l}
  extends Monoid@{u p l}
  with  hasInv : HasInv.

Notation "x '⁻¹'"
  := (@inv _ _ _ (Group_hasInv _) x)
  (at level 1)
  : algebra_scope.

(** Candidate inverse maps agree pointwise in the specified
    equality; neither their native functions nor
    their law witnesses are identified. *)

(** 逆候选映射在指定相等下逐点相等，不等同原生函数或其定律见证。 *)

Lemma inv_candidates_equiv (M : Monoid)
    (i j : M → M)
    (Hi : IsInv M i) (Hj : IsInv M j)
  : i ≈f j.
Proof.
  intros x. apply (bop_inv_unique x).
  - rewrite inv_l. reflexivity.
  - rewrite inv_r. reflexivity.
Qed.

(** Any supplied two-sided inverse respects the monoid's specified
    equality. No selected inverse extension or
    complete group is needed. *)

(** 任意给定双侧逆保持幺半群指定的相等，无须选定逆扩充或完整群。 *)

#[global]
Instance inv_proper
    {M : Monoid} {i : M → M}
    `{Hi : !IsInv M i}
  : Proper (carrier_equiv M ==> carrier_equiv M) i.
Proof.
  intros x y H. apply (bop_inv_unique y).
  - rewrite <- H, inv_l. reflexivity.
  - rewrite inv_r. reflexivity.
Qed.

(** On a fixed setoid, the selected inverse and associativity
    supply the same proof even without a packed monoid in context. *)

(** 在固定广集上，给定逆运算和结合律即可复用上述证明，
    无需在上下文中另给打包幺半群。 *)

#[global]
Instance selected_inv_proper {S : SetC}
    `{M : !HasMagma S} `{U : !HasUnit S}
    `{I : !HasInv S} `{H : !IsSemigroup S}
  : Proper ([≈S] ==> [≈S]) inv
  := inv_proper (M := MakeMonoid S M H U).

(** ** Inverse Laws

    Fix the operation and its witnesses on one setoid. This keeps
    the same laws available for either operation of a ring whenever
    the required witnesses exist. *)

(** ** 逆运算的定律

    固定一个广集上的运算及其见证。环上的任一运算只要具备相应见证，
    即可使用同一组定律。 *)

Section InverseLaws.
Context {S : SetC} `{hasMagma : !HasMagma S}
  `{H : !IsSemigroup S} `{U : !HasUnit S} `{I : !HasInv S}.

(** A left inverse agrees with the selected inverse. *)

(** 左逆与选定的逆相等。 *)

Lemma inv_unique (x y : S) (E : bop y x ≈S bop_unit)
  : y ≈S inv x.
Proof.
  apply (@bop_inv_unique (MakeMonoid S hasMagma H U) x).
  - exact E.
  - apply inv_r.
Qed.

(** Taking inverses twice recovers the original element. *)

(** 连续取逆两次恢复原元素。 *)

Lemma inv_inv (x : S)
  : inv (inv x) ≈S x.
Proof.
  symmetry. apply inv_unique.
  rewrite inv_r. reflexivity.
Qed.

End InverseLaws.

(** In a packed group the inverse fixes the unit and reverses
    the order of a product. *)

(** 在打包的群中，取逆保持单位元并反转乘积的次序。 *)

Section Group.
Context {G : Group}.

(** The unit is its own inverse. *)

(** 单位元的逆仍是单位元。 *)

Lemma inv_unit
  : (1 : G)⁻¹ ≈S 1.
Proof.
  symmetry. apply inv_unique.
  rewrite unit_l. reflexivity.
Qed.

(** The inverse of a product reverses the order of its factors. *)

(** 乘积的逆反转因子次序。 *)

Lemma inv_bop (x y : G)
  : (x ⋅ y)⁻¹ ≈S y⁻¹ ⋅ x⁻¹.
Proof.
  symmetry. apply inv_unique.
  rewrite assoc, <- (assoc x⁻¹), inv_l.
  rewrite unit_l, inv_l. reflexivity.
Qed.

(** Group inversion packaged as a respectful map. *)

(** 将群逆组合为保相等映射。 *)

#[program]
Definition inv_resp
  : G →r G
  := MakeFunS_resp
    {|resp_func x := x⁻¹
    ; resp_proper := selected_inv_proper
    |}.

End Group.
