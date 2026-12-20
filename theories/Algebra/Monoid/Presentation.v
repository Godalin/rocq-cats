From Cats Require Export
  Algebra.Monoid.Category
  Cat.OneObject.

#[local]
Open Scope algebra_scope.

(** * Monoids as Strict One-Object Categories

    Multiplication has the order of composition. The literal [unit]
    presentation is functorial on homomorphisms. Conversely, the
    action of a functor on the chosen
    endomorphisms preserves the same order. *)

(** * 幺半群作为严格单对象范畴

    乘法顺序与复合一致。以 [unit] 为对象类型的呈现对同态具有函子性。
    反过来，函子在指定自态射上的作用保持同样的顺序。 *)

#[program]
Definition MonoidOneObj (M : Monoid)
  : OneObj
  := MakeOneObj (MonoidOneObjCat M) {|sole := tt|}.

(** The path must reduce when transporting an
    arrow from [tt] to [tt]. *)

(** 从 [tt] 到 [tt] 运输态射时需要这条路径可计算。 *)

Next Obligation. destruct X. reflexivity. Defined.

(** Pointwise equality on the arrows of [B(M)] gives a natural
    isomorphism with unit components and unit inverses. *)

(** [B(M)] 上的态射作用逐点相等给出自然同构，各分量及其逆都是单位元。 *)

Definition monoid_fct_iso {M N : Monoid}
    (F G : Fct B(M) B(N))
    (E : ∀ x : M,
      @fmap _ _ F tt tt x ≈S @fmap _ _ G tt tt x)
  : F ≅N G.
Proof.
  refine (@OneFctIso (MonoidOneObj M) (MonoidOneObj N) F G _).
  intro x. unfold one_map, sole_arrow. cbn.
  destruct (F tt), (G tt). exact (E x).
Defined.

#[program]
Definition MonoidMapF {M N : Monoid}
    (f : MonoidMap M N)
  : Fct (MonoidOneObjCat M) (MonoidOneObjCat N)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ x := f x
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. exact (func_proper f). Qed.
Next Obligation. apply map_one. Qed.
Next Obligation. apply map_mul. Qed.

#[program]
Definition MonoidOneObjF
  : Fct MonoidCat OneObjCat
  := MakeFct
    {|fobj := MonoidOneObj
    ; fmap _ _ := MonoidMapF
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E x. exact (E x). Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** Extracting Endomorphisms

    Return the endomorphism monoid of the chosen object. No extra
    multiplication or inverse is selected. *)

(** ** 提取自态射

    取指定对象的自态射幺半群，不另选乘法或逆。 *)

Definition OneObjMonoid (C : OneObj)
  := EndMonoid C (sole C).

#[program]
Definition one_monoid_map {C D : OneObj}
    (F : Fct C D)
  : MonoidMap (OneObjMonoid C) (OneObjMonoid D)
  := @MakeMonoidMap _ _ (MakeFunS_resp {|resp_func := one_map F|})
    {|map_mul := _|} {|map_one := _|}.
Next Obligation.
  change (sole_arrow (fmap F (x ∘ y))
    ≈ sole_arrow (fmap F x) ∘ sole_arrow (fmap F y)).
  rewrite fmap_comp. apply sole_arrow_comp.
Qed.
Next Obligation.
  change (sole_arrow (fmap F id[sole C]) ≈ id[sole D]).
  rewrite fmap_id. apply sole_arrow_id.
Qed.

#[program]
Definition OneObjMonoidF
  : Fct OneObjCat MonoidCat
  := MakeFct
    {|fobj := OneObjMonoid
    ; fmap _ _ := one_monoid_map
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros F G E x. exact (E x). Qed.
Next Obligation. intro x. apply sole_arrow_end. Qed.
Next Obligation. intro x. apply one_map_comp. Qed.

(** ** Comparing the Two Round Trips

    On monoids the underlying map is the identity. On categories the
    comparison includes the chosen object, and its inverse aligns the
    endpoints of every arrow with that object. *)

(** ** 比较两次往返

    在幺半群上，底层映射是恒等映射。在范畴上，比较函子嵌入指定对象，
    逆函子把每个态射的端点对齐到该对象。 *)

#[program]
Definition SoleEndF (C : OneObj)
  : Fct C (MonoidOneObjCat (OneObjMonoid C))
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ := sole_arrow
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. exact (sole_arrow_id X). Qed.
Next Obligation. exact (sole_arrow_comp f g). Qed.

#[program]
Definition MonoidOneObjRoundtripN
  : OneObjMonoidF ∘F MonoidOneObjF ⇒ @IdF MonoidCat
  := MakeNat {|nt M := MakeMonoidMap id_resp|}
      {|nat_naturality := _|}.
Next Obligation. intro x. reflexivity. Qed.

Definition monoid_one_obj_roundtrip_iso
  : OneObjMonoidF ∘F MonoidOneObjF ≅N @IdF MonoidCat.
Proof.
  exists MonoidOneObjRoundtripN. intro M.
  exists (MakeMonoidMap id_resp). split; intro x; reflexivity.
Defined.

#[program]
Definition OneObjMonoidRoundtripN
  : MonoidOneObjF ∘F OneObjMonoidF ⇒ @IdF OneObjCat
  := MakeNat {|nt C := EndMonoidInclusionF C (sole C)|}
      {|nat_naturality := _|}.
Next Obligation.
  intro x. apply sole_arrow_end.
Qed.

Definition one_obj_monoid_roundtrip_iso
  : MonoidOneObjF ∘F OneObjMonoidF ≅N @IdF OneObjCat.
Proof.
  exists OneObjMonoidRoundtripN. intro C.
  exists (SoleEndF C). split; intro x.
  - exact (sole_arrow_end (C := C) x).
  - exact (sole_arrow_end (sole_arrow x)).
Defined.

(** The comparison uses functors with equality at the chosen object.
    Both composites are naturally isomorphic to the identity. *)

(** 比较使用带指定点处相等的函子。两个复合都自然同构于恒等函子。 *)

Definition monoid_one_obj_equiv
  : MonoidCat ≃C OneObjCat
  := (MonoidOneObjF; (OneObjMonoidF;
       (monoid_one_obj_roundtrip_iso, one_obj_monoid_roundtrip_iso))).

(** The comparisons agree after either functor. In the usual triangle
    identities the unit is the inverse of the first comparison. *)

(** 两个比较在任一函子下相容。按通常的三角恒等式写法，单位取第一个
    比较的逆。 *)

Lemma monoid_one_obj_triangle (M : Monoid)
  : fmap MonoidOneObjF (monoid_one_obj_roundtrip_iso.1 M)
    ≈ one_obj_monoid_roundtrip_iso.1 (MonoidOneObjF M).
Proof. intro x. reflexivity. Qed.

Lemma one_obj_monoid_triangle (C : OneObj)
  : fmap OneObjMonoidF (one_obj_monoid_roundtrip_iso.1 C)
    ≈ monoid_one_obj_roundtrip_iso.1 (OneObjMonoidF C).
Proof. intro x. exact (sole_arrow_end (C := C) x). Qed.
