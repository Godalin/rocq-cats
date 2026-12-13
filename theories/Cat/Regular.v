From Cats Require Export
  Cat.Core
  Cat.Terminal
  Cat.Pullback
  Cat.RegularFactorization
  Cat.RegularEpiPullback.
From Cats Require Import
  Cat.Product.Core
  Cat.Equalizer
  Cat.Shape.Finite
  Cat.Limit.Core
  Cat.Limit.Finite.

(** * Regular Categories with Shared Choices

    Store one native category and four components on that same category.
    Terminal objects and pullbacks form the finite-limit basis; regular
    factorization and stability remain the already defined operations. *)

(** * 共享选择的正规范畴

    保存一个原生范畴及同一范畴上的四个成分。终对象与拉回构成有限极限基础；
    正规分解与稳定性仍为已经定义的运算。 *)

Minks.Struct RegularCat
  over category : Cat
  with  hasTerminal as hasTerminal : HasTerminal,
        hasPullback as hasPullback : HasPullback,
        hasRegularFactorization as hasRegularFactorization : HasRegularFactorization,
        isRegularEpiPullbackStable as isRegularEpiPullbackStable : IsRegularEpiPullbackStable
  exports IsRegular [category].

(** ** Explicit Finite-Limit Views

    The relative interface shares the four stored components. Derive products,
    equalizers and finite-shape limits explicitly from terminal objects and
    pullbacks, without storing or globally enabling additional choices. *)

(** ** 显式有限极限视图

    相对接口共享四个所存成分。由终对象和拉回显式导出积、等化子和有限形状极限，
    不存储或全局启用额外选择。 *)

Section RegularFiniteLimits.
Context {C : Cat} `{RC : !IsRegular C}.

(** Reuse the products over the same stored terminal and pullbacks. *)

(** 复用相同所存终对象与拉回之上的积。 *)

Definition RegularProducts : HasProduct C := PullbackProduct.

(** Reuse diagonal pullbacks for equalizers with that same basis. *)

(** 在同一基础上复用对角拉回作为等化子。 *)

Definition RegularEqualizers : HasEqualizer C := PullbackEqualizer.

(** Reuse the general finite-shape construction on the stored basis. *)

(** 在所存基础上复用一般有限形状构造。 *)

Definition RegularFiniteLimits {J : Cat} `{HJ : !HasFiniteHomCover J}
  : HasLimitsOfShape C J := PullbackFiniteLimits.

End RegularFiniteLimits.
