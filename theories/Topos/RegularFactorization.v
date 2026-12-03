From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.RegularFactorization
  Topos.Sub
  Topos.Image
  Topos.RegularEpi.

(** * Explicit Regular Factorization Choices from a Topos

    Repackage the original image object, factor, inclusion, equation and
    regularity witness. Importing this module enables no default instance. *)

(** * 从拓扑斯显式提供正规分解选择

    重新打包原像对象、因子、包含、方程与正规性见证；导入本模块不启用默认实例。 *)

Section ToposRegularFactorization.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** Retain every original component in the single transparent choice. *)

(** 在唯一透明选择中保留每个原成分。 *)

Program Definition ToposRegularFactorization : HasRegularFactorization C
  := {|regular_factorization A B f :=
        (ToposImage f; (topos_image_factor f; (sub_mono _ (ToposImage f);
          (topos_image_factor_comm f, topos_image_factor_regular f))))|}.

End ToposRegularFactorization.
