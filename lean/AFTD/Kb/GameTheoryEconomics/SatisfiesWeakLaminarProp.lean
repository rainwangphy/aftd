import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeakLaminarProp
import AFTD.Kb.GameTheoryEconomics.IsWeakLaminarInstance

/-!
# satisfies_weak_laminar_prop

Topic: social_choice   Node: bf06068aa360

Provenance: formalization of a published result. Source: arXiv:2612.37812 Definition 7

For a finite type C with decidable equality, a committee rule R mapping every finite nonempty type V with decidable equality, profile A : V → Finset C, and natural k to a Finset (Finset C) satisfies weak laminar proportionality if for all finite nonempty types V with decidable equality, profiles A, and k : ℕ, whenever is_weak_laminar_instance A k holds, every W ∈ R A k satisfies IsWeakLaminarProp A k W.
-/

/-- An ABC rule satisfies weak laminar proportionality if every winning committee on every weak laminar instance is weak laminar proportional. -/
def satisfies_weak_laminar_prop {C : Type*} [Fintype C] [DecidableEq C]
    (R : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      (V → Finset C) → ℕ → Finset (Finset C)) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → Finset C) (k : ℕ),
    is_weak_laminar_instance A k → ∀ W ∈ R A k, IsWeakLaminarProp A k W
