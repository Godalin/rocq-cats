From Cats.Order Require Export Upper.

#[local]
Open Scope order_scope.

(** * Filters and Order Ideals

    A filter is an inhabited upper set in which any two members
    have a common lower bound still in the set. We allow the
    improper filter. An order ideal is a filter in the dual order. *)

(** * 滤子与序理想

    滤子是非空上闭集，其中任意两元素在集内有公共下界。
    这里允许非真滤子。序理想是对偶序上的滤子。 *)

Minks.Mixin IsFilter (P : Preorder) (U : P → Type)
  extends IsUpper P U
  :=
  { filter_inhabited : ∃ x, U x
  ; filter_bound (x y : P)
    : U x → U y → ∃ z, U z ∧ (z ≤ x ∧ z ≤ y)
  }.

Minks.Struct OrderFilter@{u e r m +} (P : Preorder@{u e r})
  extends UpperSet@{u e r m} P
  with  isFilter : IsFilter [P, upperMember, isUpper].

(** The generator itself witnesses both requirements. *)

(** 生成元本身同时见证非空性与有向性。 *)

Definition PrincipalFilter@{u e r m} {P : Preorder@{u e r}}
    (x : P)
  : OrderFilter@{u e r m} P.
Proof.
  refine (OrderFilterOfUpperSet P (PrincipalUpper x)
    {|filter_inhabited := (x; reflexivity x)
    ; filter_bound := _
    |}).
  intros y z p q. exists x. exact (reflexivity x, (p, q)).
Defined.

(** ** Filters and Binary Meets

    In a preorder with chosen meets, downward directedness of
    an upper set is equivalent to closure under binary meets. *)

(** ** 滤子与二元下确界

    在选定二元下确界的预序中，上闭集向下有向等价于
    对二元下确界封闭。 *)

Section FilterMeets.
Context {P : Preorder} `{!HasMeet P}.

Definition filter_meet (F : OrderFilter P) (x y : P)
    (u : F x) (v : F y)
  : F (x ⊓ y).
Proof.
  destruct (filter_bound x y u v) as [z [w [p q]]].
  exact (upper_closed z (x ⊓ y) (leq_meet p q) w).
Defined.

Definition FilterOfMeet (U : UpperSet P) (h : ∃ x, U x)
    (k : ∀ x y : P, U x → U y → U (x ⊓ y))
  : OrderFilter P
  := OrderFilterOfUpperSet P U
    {|filter_inhabited := h
    ; filter_bound x y u v :=
        (x ⊓ y; (k x y u v, (meet_leq_l x y, meet_leq_r x y)))
    |}.

End FilterMeets.

(** ** Order Ideals

    A filter in [P^od] is an inhabited lower set in [P].
    Each pair of its elements has a common upper bound in
    the ideal. With binary joins, one can take their join. *)

(** ** 序理想

    [P^od] 中的滤子是 [P] 中的非空下闭集，其中任意两元素
    在集内有公共上界。若有二元上确界，就可取它作为公共上界。 *)

Definition OrderIdeal (P : Preorder)
  := OrderFilter P^od.

Definition ideal_inhabited {P : Preorder} (I : OrderIdeal P)
  : ∃ x, I x
  := @filter_inhabited P^od I _ _.

Definition ideal_bound {P : Preorder} (I : OrderIdeal P) (x y : P)
  : I x → I y → ∃ z, I z ∧ (x ≤ z ∧ y ≤ z)
  := @filter_bound P^od I _ _ x y.

Definition PrincipalIdeal@{u e r m} {P : Preorder@{u e r}}
    (x : P)
  : OrderIdeal@{u e r m} P
  := PrincipalFilter (P := P^od) x.

Definition ideal_join {P : Preorder} `{!HasJoin P}
    (I : OrderIdeal P) (x y : P) (u : I x) (v : I y)
  : I (x ⊔ y)
  := @filter_meet P^od dualMeet I x y u v.

Definition IdealOfJoin {P : Preorder} `{!HasJoin P}
    (U : LowerSet P) (h : ∃ x, U x)
    (k : ∀ x y : P, U x → U y → U (x ⊔ y))
  : OrderIdeal P
  := @FilterOfMeet P^od dualMeet U h k.
