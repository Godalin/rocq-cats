From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.RegularEpiPullback
  Topos.Sub
  Topos.RegularEpi.

(** * Explicit Pullback Stability from Topos Choices

    Use the named pullback choice only for the kernel pair of the actual
    leg [v]. The supplied vertex and both legs remain unchanged. *)

(** * 从拓扑斯选择显式提供拉回稳定性

    具名拉回选择仅用于实际腿 [v] 的核对，给定顶点和两条腿保持不变。 *)

Section ToposRegularEpiPullback.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** This transparent conversion preserves the existing coequalizer data.
    It is not registered as a default instance. *)

(** 此透明转换保留已有余等化数据，不注册为默认实例。 *)

Program Definition ToposRegularEpiPullbackStable : IsRegularEpiPullbackStable C
  := {|regular_epi_pullback_stable A B Z P e k u v H E :=
        topos_pullback_regular_epi H E
          (pullback_universal (f := v) (g := v))|}.

End ToposRegularEpiPullback.
