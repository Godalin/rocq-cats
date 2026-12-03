From Cats Require Import
  Cat.Regular
  Topos.Core
  Topos.RegularFactorization
  Topos.RegularEpiPullback.

(** * An Explicit Regular View of a Topos

    Keep the original category, terminal object and pullbacks. The other
    two components are the received explicit constructions on these same
    pullbacks. This view neither changes Topos inheritance nor enables a
    default relative regular interface. *)

(** * 拓扑斯的显式正规视图

    保留原范畴、终对象及拉回，另外两个成分是同一拉回上的已接收显式构造。
    此视图既不改变拓扑斯继承关系，也不启用默认的相对正规接口。 *)

Definition ToposToRegularCat (C : Topos) : RegularCat
  := RegularCatOfCatCarrier {|Cat.Regular.CatCarrierToCat := (C : Cat)|}
       (Cat.Cartesian.Core.hasTerminal (CCCToCartCat (ToposToCCC C)))
       (Topos.Core.hasPullback C)
       (@ToposRegularFactorization C _ _ (Topos.Core.hasPullback C) _ _)
       (@ToposRegularEpiPullbackStable C _ _ (Topos.Core.hasPullback C) _ _).
