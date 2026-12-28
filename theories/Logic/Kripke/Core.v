From Cats.Order Require Export Upper.

#[local]
Open Scope order_scope.

(** * Kripke Frames and Models

    Accessibility respects the specified equality of worlds.
    It need not be reflexive or transitive. A valuation assigns
    a respectful predicate to each atom. Persistence will be
    a separate condition for logics that need it. *)

(** * 克里普克框架与模型

    可达关系尊重世界的指定相等，不预设自反性或传递性。
    赋值为每个原子指定保相等的谓词。需要持久性的逻辑
    再单独要求这一条件。 *)

Minks.Mixin HasAccess (W : SetC)
  :=
  { access : W → W → Type
  ; access_proper :: Proper ([≈S] ==> [≈S] ==> iffT) access
  }.

Arguments access {_ _} _ _.

Minks.Struct KripkeFrame
  extends SetBase
  with  hasAccess : HasAccess.

Minks.Mixin HasValuation (V : Type) (W : SetC)
  :=
  { holds : V → W → Type
  ; holds_proper (p : V) :: Proper ([≈S] ==> iffT) (holds p)
  }.

Arguments holds {_ _ _} _ _.

Minks.Struct KripkeModel (V : Type)
  extends KripkeFrame
  with  hasValuation : HasValuation [V, baseSet].

(** Reverse accessibility, leaving the worlds unchanged. *)

(** 反转可达关系，保留世界及其相等。 *)

Definition ConverseFrame (K : KripkeFrame)
  : KripkeFrame
  := MakeKripkeFrame K
    {|access x y := access y x
    ; access_proper x y e a b h := access_proper a b h x y e
    |}.

(** A preorder supplies accessibility and an upper set
    supplies an atom whose truth persists along that order. *)

(** 预序给出可达关系，上集给出真值沿该序保持的原子命题。 *)

Definition PreorderFrame (P : Preorder)
  : KripkeFrame
  := MakeKripkeFrame P
    {|access := @leq P _; access_proper := leq_proper|}.

Definition UpperModel {P : Preorder} {V : Type}
    (v : V → UpperSet P)
  : KripkeModel V
  := KripkeModelOfKripkeFrame V (PreorderFrame P)
    {|holds p := v p; holds_proper p := upper_proper (v p)|}.
