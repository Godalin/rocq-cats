From Cats Require Export Instance.Bool.CocyclePairCompleteConjugacy.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * All Actual Maps Commuting with a Boolean-Pair Map

    Use the accepted six normal forms and their same adjugate coordinate
    inverse. Parameters are native coefficient codes, not a new algebra
    bundle or default choice; redundant parameters are allowed. *)

(** * 与 Boolean 对映射交换的全部实际映射

    使用已接收的六个标准形及其同一伴随坐标逆。参数是原生系数编码，
    并非新代数 bundle 或默认选择；允许冗余参数。 *)

(** The zero and identity admit every code. The other forms have diagonal,
    upper-triangular, symmetric or cycle-polynomial coefficient data. *)

(** 零与恒等允许全部编码；其余标准形分别具有对角、上三角、对称或循环多项式系数数据。 *)

Definition BoolPairCentralizerForm (c d : BoolPairEndCode) : BoolPairEndCode
  := let '((a,b),(e,f)) := d in
     match BoolPairConjugacyNormal c with
     | ((true,false),(false,false)) => ((a,false),(false,f))
     | ((false,false),(true,false)) => ((a,false),(e,a))
     | ((false,true),(true,false)) => ((a,b),(b,a))
     | ((false,true),(true,true)) => ((a,b),(b,xorb a b))
     | _ => d
     end.

(** Conjugate back with the original selected adjugate, not another inverse. *)

(** 用原所选伴随反向共轭，而非另一逆。 *)

Definition BoolPairCentralizerCode (c d : BoolPairEndCode) : BoolPairEndCode
  := let q := BoolPairConjugator c in
     BoolPairEndComp (BoolPairEndComp (BoolPairEndAdj q) (BoolPairCentralizerForm c d)) q.

(** Every supplied parameter produces a commuting code. *)

(** 每个给定参数均产生交换编码。 *)

Lemma bool_pair_centralizer_code_sound (c d : BoolPairEndCode)
  : BoolPairEndComp c (BoolPairCentralizerCode c d) =
    BoolPairEndComp (BoolPairCentralizerCode c d) c.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; vm_compute; reflexivity.
Qed.

(** A given commuting code is recovered from its original forward coordinate change. *)

(** 给定交换编码由其原正向坐标变换恢复。 *)

Lemma bool_pair_centralizer_code_complete (c d : BoolPairEndCode)
  (E : BoolPairEndComp c d = BoolPairEndComp d c)
  : BoolPairCentralizerCode c
      (BoolPairEndComp (BoolPairEndComp (BoolPairConjugator c) d)
        (BoolPairEndAdj (BoolPairConjugator c))) = d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in E; try discriminate E; vm_compute; reflexivity.
Qed.

(** Decode the supplied finite parameter on the original actual model. *)

(** 在原实际模型上解码给定有限参数。 *)

Definition BoolPairCentralizerN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (d : BoolPairEndCode)
  := BoolPairEndDecode (BoolPairCentralizerCode (BoolPairEndEncode a) d).

(** Specified equality of the original map preserves the parameterized action. *)

(** 原映射的指定相等保持参数化作用。 *)

Global Instance bool_pair_centralizer_proper : Proper (NatEq ==> eq ==> NatEq) BoolPairCentralizerN.
Proof.
  intros a b E d e H. subst e. unfold BoolPairCentralizerN.
  rewrite (bool_pair_end_encode_proper a b E). reflexivity.
Qed.

(** ** Soundness and Completeness for Given Actual Maps

    Compare the supplied maps only in NatEq, never their law records. *)

(** ** 给定实际映射的可靠性及完备性

    仅按 NatEq 比较给定映射，不比较其定律记录。 *)

Section Actual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).

(** Each explicit map commutes with the supplied original map. *)

(** 每个显式映射均与给定原映射交换。 *)

Lemma bool_pair_centralizer_sound d
  : (a ∘Nv BoolPairCentralizerN a d) ≈N (BoolPairCentralizerN a d ∘Nv a).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairCentralizerN.
  repeat rewrite bool_pair_end_encode_comp. repeat rewrite bool_pair_end_encode_decode.
  apply bool_pair_centralizer_code_sound.
Qed.

(** Recover any given commuting map, retaining the computed coordinate parameter. *)

(** 恢复任意给定交换映射，保留计算出的坐标参数。 *)

Lemma bool_pair_centralizer_complete (E : (a ∘Nv b) ≈N (b ∘Nv a))
  : b ≈N BoolPairCentralizerN a
      (BoolPairEndComp (BoolPairEndComp (BoolPairConjugator (BoolPairEndEncode a)) (BoolPairEndEncode b))
        (BoolPairEndAdj (BoolPairConjugator (BoolPairEndEncode a)))).
Proof.
  pose proof (bool_pair_end_encode_proper _ _ E) as K.
  repeat rewrite bool_pair_end_encode_comp in K.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairCentralizerN.
  rewrite bool_pair_end_encode_decode. symmetry. apply bool_pair_centralizer_code_complete. exact K.
Qed.

(** Commutation is exactly membership in this explicit finite family, without unique parameters. *)

(** 交换恰为属于此显式有限族，但不要求参数唯一。 *)

Lemma bool_pair_centralizer_iff
  : ((a ∘Nv b) ≈N (b ∘Nv a)) ↔ (∃ d : BoolPairEndCode, b ≈N BoolPairCentralizerN a d).
Proof.
  split.
  - intro E. eexists. exact (bool_pair_centralizer_complete E).
  - intros [d E]. rewrite E. apply bool_pair_centralizer_sound.
Qed.

End Actual.
