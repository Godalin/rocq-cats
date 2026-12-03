From Cats Require Export Cat.Gluing.Change Cat.Comma.Boundary.
From Cats Require Import Cat.Core Cat.Natural.

(** * Equivalent Interpretations at Fixed Endpoints

    A natural isomorphism of interpretations induces mutually inverse
    Gluing model changes up to natural isomorphism. This is ordinary
    categorical equivalence; chosen CCC preservation is a separate input. *)

(** * 固定端点处的等价解释

    解释函子的自然同构诱导在自然同构意义下互逆的粘合模型变化。这是普通
    范畴等价；选定 CCC 结构的保持性仍是独立输入。 *)

(** ** Reusing Right-Boundary Equivalence

    Keep both endpoint categories fixed. No terminal, product, exponential
    or pullback choice enters the comparison or its inverse. *)

(** ** 复用右边界等价

    固定两端范畴。比较及其逆均不使用终对象、积、指数或拉回选择。 *)

Section GluingBoundary.
Context {C D : Cat} {F F' : Fct C D} (α : F ⇒ F').

(** Specialize the original comma change with the identity left diagram. *)

(** 将原逗号变化特化到恒等左图式。 *)

Definition GluingBoundaryF : Fct (Gluing F) (Gluing F')
  := CommaRightBoundaryF IdF α.

(** Compare the identity-boundary presentations by natural isomorphism,
    retaining their common side-map action without comparing proof fields. *)

(** 以自然同构比较恒等边界表示，保留共同侧边作用，不比较证明字段。 *)

Definition gluing_boundary_change_iso
  : GluingBoundaryF ≅N GluingChangeF IdF IdF (CommaRightBoundaryN α).
Proof.
  apply comma_change_equiv_iso; intro X; reflexivity.
Defined.

(** Given inverse components, the general comma unit supplies the
    transparent comparison from identity to the round trip. *)

(** 给出分量逆后，一般逗号单位提供从恒等到往返变化的透明比较。 *)

Definition gluing_boundary_unit_iso (Hα : α ⦂ F ≅N F')
  : IdF ≅N (CommaRightBoundaryF IdF (InvN α Hα) ∘F GluingBoundaryF)
  := (CommaBoundaryUnitN IdF α Hα; comma_boundary_unit_iso IdF α Hα).

(** The counit uses the other round trip. Both triangles are the general
    comma boundary triangles, with the same identity side maps. *)

(** 余单位使用另一方向的往返变化。两条三角律就是一般逗号边界三角律，侧边
    仍为同样的恒等映射。 *)

Definition gluing_boundary_counit_iso (Hα : α ⦂ F ≅N F')
  : (GluingBoundaryF ∘F CommaRightBoundaryF IdF (InvN α Hα)) ≅N IdF
  := (CommaBoundaryCounitN IdF α Hα; comma_boundary_counit_iso IdF α Hα).

End GluingBoundary.
