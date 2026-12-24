import AFTD.Prelude
import AFTD.Kb.LogicFoundations.MtlFormula

/-!
# MtlDeriv

Topic: proof_theory   Node: eaf5eecb766f

Provenance: formalization of a published result. Source: arXiv:2612.36986, Section 2.2

The derivability relation MtlDeriv : List MtlFormula → List MtlFormula → Prop for the sequent calculus of propositional monoidal t-norm logic (MTL), with constructors: ax_id (A ⇒ A); cut (from Γ ⇒ [A] and A :: Δ ⇒ Θ infer Γ ++ Δ ⇒ Θ); exchange (from Γ ⇒ Θ and Γ.Perm Δ infer Δ ⇒ Θ); weakening_left (from Δ ⇒ Θ infer Γ ++ Δ ⇒ Θ); weakening_right (from Γ ⇒ [] infer Γ ⇒ [B]); bot_left ([bot] ⇒ []); bot_right (from Γ ⇒ [bot] infer Γ ⇒ []); top_left (from Γ ⇒ Θ infer top :: Γ ⇒ Θ); top_right ([] ⇒ [top]); mul_left (from A :: B :: Γ ⇒ Θ infer mul A B :: Γ ⇒ Θ); mul_right (from Γ ⇒ [A] and Δ ⇒ [B] infer Γ ++ Δ ⇒ [mul A B]); imp_left (from Γ ⇒ [A] and B :: Δ ⇒ Θ infer imp A B :: Γ ++ Δ ⇒ Θ); imp_right (from A :: Γ ⇒ [B] infer Γ ⇒ [imp A B]); and_left1 (from A :: Γ ⇒ Θ infer and A B :: Γ ⇒ Θ); and_left2 (from B :: Γ ⇒ Θ infer and A B :: Γ ⇒ Θ); and_right (from Γ ⇒ [A] and Γ ⇒ [B] infer Γ ⇒ [and A B]); or_left (from A :: Γ ⇒ Θ and B :: Γ ⇒ Θ infer or A B :: Γ ⇒ Θ); or_right1 (from Γ ⇒ [A] infer Γ ⇒ [or A B]); or_right2 (from Γ ⇒ [B] infer Γ ⇒ [or A B]); and prelinearity ([] ⇒ [or (imp A B) (imp B A)]).
-/

/-- Sequent calculus derivability for propositional monoidal t-norm logic (MTL). -/
inductive MtlDeriv : List MtlFormula → List MtlFormula → Prop where
  | ax_id (A : MtlFormula) :
      MtlDeriv [A] [A]
  | cut (Γ Δ : List MtlFormula) (A : MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv Γ [A] → MtlDeriv (A :: Δ) Θ → MtlDeriv (Γ ++ Δ) Θ
  | exchange (Γ Δ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv Γ Θ → Γ.Perm Δ → MtlDeriv Δ Θ
  | weakening_left (Γ Δ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv Δ Θ → MtlDeriv (Γ ++ Δ) Θ
  | weakening_right (Γ : List MtlFormula) (B : MtlFormula) :
      MtlDeriv Γ [] → MtlDeriv Γ [B]
  | bot_left :
      MtlDeriv [MtlFormula.bot] []
  | bot_right (Γ : List MtlFormula) :
      MtlDeriv Γ [MtlFormula.bot] → MtlDeriv Γ []
  | top_left (Γ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv Γ Θ → MtlDeriv (MtlFormula.top :: Γ) Θ
  | top_right :
      MtlDeriv [] [MtlFormula.top]
  | mul_left (A B : MtlFormula) (Γ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv (A :: B :: Γ) Θ → MtlDeriv (MtlFormula.mul A B :: Γ) Θ
  | mul_right (A B : MtlFormula) (Γ Δ : List MtlFormula) :
      MtlDeriv Γ [A] → MtlDeriv Δ [B] → MtlDeriv (Γ ++ Δ) [MtlFormula.mul A B]
  | imp_left (A B : MtlFormula) (Γ Δ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv Γ [A] → MtlDeriv (B :: Δ) Θ → MtlDeriv (MtlFormula.imp A B :: Γ ++ Δ) Θ
  | imp_right (A B : MtlFormula) (Γ : List MtlFormula) :
      MtlDeriv (A :: Γ) [B] → MtlDeriv Γ [MtlFormula.imp A B]
  | and_left1 (A B : MtlFormula) (Γ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv (A :: Γ) Θ → MtlDeriv (MtlFormula.and A B :: Γ) Θ
  | and_left2 (A B : MtlFormula) (Γ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv (B :: Γ) Θ → MtlDeriv (MtlFormula.and A B :: Γ) Θ
  | and_right (A B : MtlFormula) (Γ : List MtlFormula) :
      MtlDeriv Γ [A] → MtlDeriv Γ [B] → MtlDeriv Γ [MtlFormula.and A B]
  | or_left (A B : MtlFormula) (Γ : List MtlFormula) (Θ : List MtlFormula) :
      MtlDeriv (A :: Γ) Θ → MtlDeriv (B :: Γ) Θ → MtlDeriv (MtlFormula.or A B :: Γ) Θ
  | or_right1 (A B : MtlFormula) (Γ : List MtlFormula) :
      MtlDeriv Γ [A] → MtlDeriv Γ [MtlFormula.or A B]
  | or_right2 (A B : MtlFormula) (Γ : List MtlFormula) :
      MtlDeriv Γ [B] → MtlDeriv Γ [MtlFormula.or A B]
  | prelinearity (A B : MtlFormula) :
      MtlDeriv [] [MtlFormula.or (MtlFormula.imp A B) (MtlFormula.imp B A)]
