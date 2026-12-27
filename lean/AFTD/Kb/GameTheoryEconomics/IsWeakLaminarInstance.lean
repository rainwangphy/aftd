import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeakLaminarProp

/-!
# is_weak_laminar_instance

Topic: social_choice   Node: 1f9eb29b0828

Provenance: formalization of a published result. Source: arXiv:2612.37812 Definition 7

An approval profile A on finite nonempty voter set V and committee size k form a weak laminar instance if there exists a committee W such that IsWeakLaminarProp A k W holds.
-/

/-- An approval profile and committee size form a weak laminar instance if they admit at least one weak laminar proportional committee. -/
def is_weak_laminar_instance {C : Type*} [DecidableEq C]
    {V : Type} [Fintype V] [Nonempty V] (A : V → Finset C) (k : ℕ) : Prop := ∃ W, IsWeakLaminarProp A k W
