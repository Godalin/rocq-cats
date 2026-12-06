From Cats Require Export
  Cat.Computational.Arrow.Symmetric.

(** * Freyd Categories

    A Freyd category is a computational Arrow over cartesian values. The
    pure functor and the single chosen context action are exactly those of
    the Arrow. Its actual computations are indexed by the value objects;
    the ambient computation category need not have finite products. *)

(** * Freyd 范畴

    Freyd 范畴是笛卡尔值范畴上的计算 Arrow。纯函子和唯一选定的上下文作用沿用
    Arrow 的数据。实际计算以值对象为索引；环境计算范畴不必有有限积。 *)

(** The selected finite products determine the monoidal structure of the
    values. No second choice of tensor or unit, nor an object equality
    witness relating two choices, is stored. *)

(** 选定有限积决定值侧的幺半结构。不另选张量或单位，也不存储连接两套选择的
    对象相等见证。 *)

Definition FreydCat (C K : Cat) `{HC : !HasCart C}
  : Type
  := @Arrow C K (@CartCat_HasMonoidal C HC).

(** The classical view uses the value products and terminal object as its
    tensor and unit. The pure inclusion [ArrowPureF] is identity on objects
    and has central image. Right action and structural isomorphisms are
    derived from the Arrow and the selected cartesian structure. This does
    not give computation products or unrestricted effect interchange. *)

(** 经典视图直接将值积及终对象用作计算张量及单位。[ArrowPureF] 在对象上恒等，
    纯像是中心态射。右作用与结构同构由 Arrow 和选定笛卡尔结构导出；这并不
    提供计算侧的积或任意效应的交换律。 *)

Definition FreydPremonoidal {C K : Cat}
    `{HC : !HasCart C} (A : FreydCat C K)
  : SymPremonoidalCat
  := ArrowSymPremonoidal A.
