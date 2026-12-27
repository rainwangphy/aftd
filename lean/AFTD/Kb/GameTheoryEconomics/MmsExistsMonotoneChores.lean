import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_exists_monotone_chores

Topic: fair_division   Node: b9a21606739e

Provenance: formalization of a published result. Source: Uriel Feige, On MMS allocations with few items, arXiv:2610.06125, Section 1, monotone valuations over chores.

For natural numbers n and m, mms_exists_monotone_chores n m means that for every profile of n real valuations on subsets of m chores, each nonincreasing under inclusion and zero on the empty set, there is an assignment of every chore to one agent in which each agent values their bundle at least at their maximin_share among n agents. Empty bundles are allowed.
-/

def mms_exists_monotone_chores (n m : ℕ) : Prop := ∀ v : Fin n → Finset (Fin m) → ℝ, (∀ i, Antitone (v i) ∧ v i ∅ = 0) →
    ∃ σ : Fin m → Fin n, ∀ i, maximin_share (v i) n ≤ v i (bundle_of σ i)
