From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Subobject
  Cat.SubobjectIntersection
  Cat.Image
  Cat.Limit.Finite
  Topos.Sub
  Topos.Representation
  Topos.Conjunction
  Topos.PredicateOrder
  Topos.Image
  Topos.Exists
  Topos.BeckChevalley.

(** * Stable Images and Epimorphisms

    The image predicate is existential quantification of truth. Existing
    Beck–Chevalley therefore transports chosen images through arbitrary
    supplied pullbacks, retaining comparison factors. The general image
    theorem then proves the stable factor epimorphic. *)

(** * 稳定的像与满态射

    像谓词是真谓词的存在量化。已有 Beck–Chevalley 因而沿任意给定拉回
    传递选定像，并保留比较因子；一般像定理随后证明稳定分解因子为满态射。 *)

(** ** Images as Existential Predicates

    Fix the same terminal, classifier, pullback, product and relative
    exponential choices used by the existing image and quantifier
    constructions. No image-stability axiom is supplied. *)

(** ** 作为存在谓词的像

    固定既有像与量词构造使用的同一终对象、分类子、拉回、积及相对指数选择。
    不给定像稳定性公理。 *)

Section ImageStability.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** The image and the existential of truth have the same containing
    predicates. Retain the actual minimality and adjunction factors. *)

(** 像与真谓词的存在量化具有相同的包含谓词；保留实际最小性与伴随因子。 *)

Definition predicate_image_exists {X Y : C} (f : Hom X Y)
  : (image_predicate f ⊢Ω ∃Ω[f] (truth ∘ !))
    ∧ (∃Ω[f] (truth ∘ !) ⊢Ω image_predicate f).
Proof.
  split.
  - apply image_predicate_le.
    exact (fst (predicate_le_eq _ _)
      (predicate_le_top _, predicate_exists_intro f (truth ∘ !))).
  - apply (snd (predicate_exists_universal f (truth ∘ !) (image_predicate f))).
    exact (snd (classified_sub_congr (image_predicate_factor f))).
Defined.

(** Mutual entailment identifies these predicates in the specified equality. *)

(** 相互蕴含按指定相等识别这两个谓词。 *)

Theorem image_predicate_exists {X Y : C} (f : Hom X Y)
  : image_predicate f ≈ ∃Ω[f] (truth ∘ !).
Proof. exact (fst (predicate_le_eq _ _) (predicate_image_exists f)). Qed.

(** The image equation follows from existential BC and substitution of truth. *)

(** 像方程由存在 BC 与真谓词的代入律导出。 *)

Theorem image_predicate_pullback {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : image_predicate f ∘ k ≈ image_predicate v.
Proof.
  rewrite !image_predicate_exists, (exists_base_change H).
  apply exists_predicate_proper; [reflexivity |].
  rewrite comp_assoc, term_comp_l. reflexivity.
Qed.

(** ** Stable Factorizations

    A supplied pullback square determines the pulled-back image. Use
    actual existential BC factors between the classification boundaries,
    rather than selecting new factors from the image equation alone. *)

(** ** 稳定分解

    给定拉回方形确定像的逆像。在分类边界之间使用实际存在 BC 因子，
    不仅从像方程重新选择比较因子。 *)

Section StableFactorization.
Context {X Y Z P : C}
  {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
  (H : is_pullback f k P u v).

(** The chosen inverse image and the chosen image of the pulled-back arrow
    retain two comparison factors through the existing BC correspondence. *)

(** 选定逆像与拉回箭头的选定像，通过已有 BC 对应保留两个比较因子。 *)

Definition topos_image_pullback
  : Sub_fmap k (ToposImage f) ~Sub ToposImage v.
Proof.
  pose (A := classified_sub_precomp k (image_predicate f)).
  pose (F := predicate_image_exists f).
  pose (V := predicate_image_exists v).
  pose (B := predicate_exists_base_change H (truth ∘ !)).
  assert (T : (truth ∘ !) ∘ u ≈ truth ∘ !).
  { rewrite comp_assoc, term_comp_l. reflexivity. }
  pose (E := classified_sub_congr T). split.
  - exact (sub_factor_comp (snd A)
      (sub_factor_comp (predicate_le_subst k (fst F))
        (sub_factor_comp (fst B)
          (sub_factor_comp (predicate_exists_mono v (fst E)) (snd V))))).
  - exact (sub_factor_comp (fst V)
      (sub_factor_comp (predicate_exists_mono v (snd E))
        (sub_factor_comp (snd B)
          (sub_factor_comp (predicate_le_subst k (snd F)) (fst A))))).
Defined.

(** Factor the pulled-back arrow through that very inverse-image subobject. *)

(** 将拉回箭头经同一个逆像子对象分解。 *)

Definition topos_image_pullback_factor
  : Hom P (Sub_fmap k (ToposImage f))
  := (snd topos_image_pullback).1 ∘ topos_image_factor v.

(** The retained factors recover the supplied pulled-back arrow. *)

(** 保留的因子恢复给定拉回箭头。 *)

Theorem topos_image_pullback_factor_comm
  : Sub_fmap k (ToposImage f) ∘ topos_image_pullback_factor ≈ v.
Proof.
  unfold topos_image_pullback_factor. rewrite <- comp_assoc.
  rewrite <- (snd topos_image_pullback).2. apply topos_image_factor_comm.
Qed.

(** The other projection recovers the original image factor after the
    supplied top edge. Monicity determines this boundary from the first. *)

(** 另一投影恢复原像分解因子与给定上边的复合；单态性由第一条边界确定此边界。 *)

Theorem topos_image_pullback_factor_boundary
  : pb2 k (ToposImage f) ∘ topos_image_pullback_factor
    ≈ topos_image_factor f ∘ u.
Proof.
  apply (sub_mono _ (ToposImage f)).
  rewrite <- !comp_assoc, <- (pullback_comm (f := k) (g := ToposImage f)).
  rewrite comp_assoc, topos_image_pullback_factor_comm, topos_image_factor_comm.
  symmetry. exact (fst H).
Qed.

(** Transfer the existing least-image property through the retained
    subobject comparison; its witnesses remain the actual factors. *)

(** 经保留的子对象比较传递已有最小像性质；见证仍是实际分解因子。 *)

Definition topos_image_pullback_is_image
  : is_image v (sub_mono _ (Sub_fmap k (ToposImage f))).
Proof.
  split.
  - exists topos_image_pullback_factor.
    symmetry. apply topos_image_pullback_factor_comm.
  - intros s Hs.
    exact (sub_factor_comp (fst topos_image_pullback) (topos_image_minimal v s Hs)).
Defined.

(** The existing equalizer-only image theorem proves this retained factor
    epimorphic, without reconstructing its cancellation argument. *)

(** 已有仅需等化子的像定理证明所保留因子为满态射，不重建其消去论证。 *)

Theorem topos_image_pullback_factor_epi
  : is_epi topos_image_pullback_factor.
Proof.
  exact (@image_factor_epi C (@ProductPullbackEqualizer C HP PB)
    P Z (Sub_fmap k (ToposImage f)) v
    (sub_mono _ (Sub_fmap k (ToposImage f))) topos_image_pullback_is_image
    topos_image_pullback_factor topos_image_pullback_factor_comm).
Qed.

End StableFactorization.

(** ** Epimorphisms and Truth

    Cancellation makes an epimorphism's image predicate true everywhere.
    Conversely that truth makes the identity subobject a candidate image,
    so the general image theorem proves the original arrow epimorphic. *)

(** ** 满态射与真

    消去性质使满态射的像谓词处处为真。反之，该真性质使恒等子对象成为候选像，
    故一般像定理证明原箭头为满态射。 *)

Theorem epi_image_predicate {X Y : C} (f : Hom X Y) (E : is_epi f)
  : image_predicate f ≈ truth ∘ !.
Proof.
  apply E. rewrite image_predicate_factor, comp_assoc, term_comp_l. reflexivity.
Qed.

(** Image truth is sufficient for cancellation; no choice or splitting
    of an arbitrary epimorphism is asserted. *)

(** 像为真足以推出消去性质；不假定选择，也不声称任意满态射可分裂。 *)

Theorem image_predicate_epi {X Y : C} (f : Hom X Y)
    (E : image_predicate f ≈ truth ∘ !)
  : is_epi f.
Proof.
  assert (T : is_factored_through (ToposImage f) id[Y]).
  { apply (fst (classifier_char_factor (sub_mono _ (ToposImage f)) id[Y])).
    unfold ToposImage. rewrite classified_sub_char, E, comp_id_r. reflexivity. }
  assert (I : is_image f (Mono_id : Y ↣ Y)).
  { split.
    - exists f. symmetry. apply comp_id_l.
    - intros s Hs. exact (sub_factor_comp T (topos_image_minimal f s Hs)). }
  exact (@image_factor_epi C (@ProductPullbackEqualizer C HP PB)
    X Y Y f Mono_id I f (comp_id_l f)).
Qed.

(** Every supplied pullback of an epimorphism is epimorphic, by the
    established image equation and the image-truth criterion. *)

(** 由已证像方程与像为真判据，满态射的每个给定拉回仍是满态射。 *)

Theorem topos_pullback_epi {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (E : is_epi f)
  : is_epi v.
Proof.
  apply image_predicate_epi.
  rewrite <- (image_predicate_pullback H), (epi_image_predicate f E).
  rewrite comp_assoc, term_comp_l. reflexivity.
Qed.

End ImageStability.
