From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Cartesian.Core
  Cat.Pullback.

(** * A Basis for Finite Limits *)

(** * 有限极限的一组基础 *)

(** Choose a terminal object and pullbacks. Reuse the terminal
    component of [CartCat] without choosing binary products.
    [HasFiniteLimitBasis C] selects these data on a fixed [C]. *)

(** 选取终对象和拉回。复用 [CartCat] 的终对象成分，
    无需另选二元积。[HasFiniteLimitBasis C] 在固定范畴 [C] 上
    选取这两份数据。 *)

Minks.Struct FiniteLimitCat
  extends CatBase
  with  hasTerminal,
        hasPullback : HasPullback
  exports HasFiniteLimitBasis [category].
