From Cats Require Export
  Instance.Set.Simplicial.Cocycle.Category
  Instance.Set.Simplicial.Cocycle.Equivalence.
From Cats Require Import Cat.Groupoid.CoreGpd Algebra.Group.Category.

Local Open Scope algebra_scope.

(** * Actual Cocycle Equivalences and Automorphisms

    Take the existing core of the actual model category, then its existing
    endomorphism group. Stored inverse maps remain data; equality compares
    the underlying transformations, not their inverse-law records. *)

(** * 实际 Cocycle 等价与自同构

    取实际模型范畴的已有核心，再取其已有自态射群。所存逆映射仍为数据；
    相等比较底层变换，而非其逆律记录。 *)

(** ** A Fixed Family of Model Sizes

    Fix native coefficient, equality and law sizes and independent ambient
    bounds. No global groupoid or group choices are installed. *)

(** ** 固定模型大小族

    固定原生系数、相等与定律大小及独立环境上界，不安装全局群胚或群选择。 *)

Section Automorphisms.
Universes h e l u p.
Let C := CocycleModelCat@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _}.

(** The core retains all objects and only the specified invertible maps. *)

(** 核心保留所有对象，仅保留带指定逆的可逆映射。 *)

Definition CocycleModelCore : Gpd := CoreGpd C.

(** The existing endomorphism group retains the core's selected inverses. *)

(** 已有自态射群保留核心的选定逆。 *)

Definition CocycleAutGroup (M : Monoid@{h e l}) : Group
  := @EndGroup (CoreCat C) (CoreCat_IsGpd C) M.

(** A supplied homotopy equivalence provides an arrow of the same core. *)

(** 给定同伦等价提供同一核心的态射。 *)

Definition CocycleCoreOfHomotopy {M N : Monoid@{h e l}}
    (a : @Hom C M N) (H : is_cocycle_homotopy_equiv a)
  : @Hom (CoreCat C) M N
  := (a; cocycle_homotopy_equiv_is_iso a H).

(** A self-equivalence keeps its actual map and supplied inverse in the group. *)

(** 自等价在群中保留其实际映射与给定逆。 *)

Definition CocycleAutOfHomotopy {M : Monoid@{h e l}}
    (a : @Hom C M M) (H : is_cocycle_homotopy_equiv a) : CocycleAutGroup M
  := CocycleCoreOfHomotopy a H.

(** Multiplication reads the native composite of actual maps. *)

(** 乘法读取实际映射的原生复合。 *)

Lemma cocycle_aut_mul_map {M : Monoid@{h e l}} (f g : CocycleAutGroup M)
  : (g ⋅ f).1 = g.1 ∘Nv f.1.
Proof. reflexivity. Qed.

(** Inversion reads precisely the inverse stored in the core arrow. *)

(** 取逆恰好读取核心态射中保存的逆。 *)

Lemma cocycle_aut_inv_map {M : Monoid@{h e l}} (f : CocycleAutGroup M)
  : (f⁻¹).1 = f.2.1.
Proof. reflexivity. Qed.

(** Rigidity identifies group equality with generated homotopy of actual maps.
    Neither side compares the stored inverse or its laws. *)

(** 刚性将群相等识别为实际映射的生成同伦；双方均不比较所存逆或其定律。 *)

Lemma cocycle_aut_homotopy_iff {M : Monoid@{h e l}} (f g : CocycleAutGroup M)
  : (f ≈S g) ↔
      ((f.1 : CocycleHomotopyMapS (M := M) Z²(M)) ≈S g.1).
Proof.
  split.
  - apply (snd (cocycle_all_map_homotopy_iff _ _)).
  - apply (fst (cocycle_all_map_homotopy_iff _ _)).
Qed.

End Automorphisms.
