From Cats.Logic Require Export Consequence.

#[local]
Open Scope logic_scope.

(** * Model Translations

    A translation maps models forward and preserves and
    reflects satisfaction, with the formulas fixed. *)

(** * 模型翻译

    在固定公式语言上，翻译将模型向前映射，同时保持并反映
    公式的满足关系。 *)

Minks.Mixin IsModelTranslation (F : Type)
    (S : Semantics F) (T : Semantics F) (f : S →r T)
  :=
  { translate_models (m : S) (A : F)
    : models A m ↔ models A (f m)
  }.

Arguments translate_models {_ _ _ _ _} _ _.

Minks.Struct ModelTranslation (F : Type)
    (S : Semantics F) (T : Semantics F)
  over  modelMap : FunS_resp S T
  with  isModelTranslation : IsModelTranslation [F, S, T, modelMap].

Arguments IsModelTranslation {_} _ _ _.
Arguments ModelTranslation {_} _ _.
Arguments MakeModelTranslation {_ _ _} & _ _.

#[global]
Instance id_resp_IsModelTranslation {F : Type} (S : Semantics F)
  : IsModelTranslation S S id_resp.
Proof. constructor. intros m A. reflexivity. Defined.

#[global]
Instance comp_resp_IsModelTranslation {F : Type}
    {S : Semantics F} {T : Semantics F} {U : Semantics F}
    (g : T →r U) (f : S →r T)
    `{!IsModelTranslation T U g} `{!IsModelTranslation S T f}
  : IsModelTranslation S U (g ∘r f).
Proof.
  constructor. intros m A.
  exact (transitivity (translate_models (f := f) m A)
    (translate_models (f := g) (f m) A)).
Defined.

(** When the target uses observational equality, the
    satisfaction condition already entails respectfulness. *)

(** 若目标采用观察相等，则满足条件已蕴含翻译的保相等性。 *)

Definition TranslationToPredicate {F N : Type} {S : Semantics F}
    {t : N → F → Type} (f : S → N)
    (h : ∀ m A, models A m ↔ t (f m) A)
  : ModelTranslation S (SemanticsOfPredicate t).
Proof.
  unshelve refine (MakeModelTranslation
    (MakeFunS_resp {|resp_func := f; resp_proper := _|}) _).
  - intros m n e. split; intro A.
    + exact (λ p, fst (h n A)
        (fst (models_proper A m n e) (snd (h m A) p))).
    + exact (λ p, fst (h m A)
        (snd (models_proper A m n e) (snd (h n A) p))).
  - constructor. exact h.
Defined.

(** ** Reversing Consequence

    Translate each assumption forward and take the conclusion
    back. This also transfers soundness and completeness in
    opposite directions. *)

(** ** 后承的逆向传递

    将每条假设向前翻译，再把结论带回。由此可靠性与完备性
    沿相反方向传递。 *)

Section Transfer.
Context {F : Type} {S : Semantics F} {T : Semantics F}
  (f : ModelTranslation S T).

Definition translate_context {m : S} {Γ : list F}
    (h : models_all S m Γ)
  : models_all T (f m) Γ
  := λ B i, fst (translate_models (f := f) m B) (h B i).

Definition translate_countermodel {m : S} {Γ : list F} {A : F}
    (c : is_countermodel S m Γ A)
  : is_countermodel T (f m) Γ A
  := (translate_context (fst c),
      λ p, snd c (snd (translate_models (f := f) m A) p)).

Definition translation_incl
  : consequence T ⊑ₗ consequence S.
Proof.
  intros Γ A p m h.
  exact (snd (translate_models (f := f) m A)
    (p (f m) (translate_context h))).
Defined.

Definition translation_sound {D : Consequence F}
    (h : is_sound T D)
  : is_sound S D
  := λ Γ A d, translation_incl Γ A (h Γ A d).

Definition translation_complete {D : Consequence F}
    (h : is_complete S D)
  : is_complete T D
  := λ Γ A p, h Γ A (translation_incl Γ A p).

End Transfer.
