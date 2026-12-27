From Cats Require Export
  Cat.Kernel
  Cat.Limit.Finite
  Cat.Colimit.Finite.
From Cats Require Import
  Cat.Limit.Core
  Cat.Colimit.Core.

(** * Finite Limits and Colimits in Additive Categories

    Kernels give equalizers by subtraction. Dually, cokernels
    give coequalizers. Enable the derived choices only for
    the two finite diagram constructions below. *)

(** * 加性范畴中的有限极限与余极限

    相减后取核得到等化子，对偶地用余核得到余等化子。
    仅在以下两种有限图式的构造中启用这些选择。 *)

Section AdditiveLimits.
Context {C : Cat} `{!HasAdditive C}
  {J : Cat} `{!HasFiniteHomCover J}.

#[local]
Existing Instances Kernel_HasEqualizer Cokernel_HasCoequalizer.

Definition AdditiveFiniteLimits `{!HasKernel C}
  : HasLimitsOfShape C J
  := FiniteLimits.

#[local]
Existing Instances Preadditive_HasZeroObj ZeroObj_HasInitial
  Preadditive_HasCoproduct.

Definition AdditiveFiniteColimits `{!HasCokernel C}
  : HasColimitsOfShape C J
  := FiniteColimits.

End AdditiveLimits.
