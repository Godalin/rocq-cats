From Cats Require Export
  Cat.Core
  Cat.Terminal
  Cat.Pullback
  Cat.Limit.Basis
  Cat.RegularFactorization
  Cat.RegularEpiPullback.

(** * Regular Categories with Shared Choices

    Extend the terminal object and pullbacks with regular
    factorizations and stability of regular epis under pullback. *)

(** * 共享选择的正规范畴

    在选定终对象与拉回的基础上，加入正规分解与正规满态射
    在拉回下的稳定性。 *)

Minks.Struct RegularCat
  extends FiniteLimitCat
  with  hasRegularFactorization : HasRegularFactorization,
        isRegularEpiPullbackStable
          : IsRegularEpiPullbackStable
  exports IsRegular [category].
