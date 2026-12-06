import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalRetainedRowsPoissonCounterexample
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# uniform_transversal_retained_rows_poisson_counterexample_profile

Topic: combinatorics   Node: e96885867fa4

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2; supporting finite profile for experiment 52707.

In the explicit retained-row Poisson counterexample, coverageFamily has six 3-element rows and transversal number three. The family retained consists of three rows of coverageFamily, and coverEvent holds exactly when all those retained rows are hit.
-/

open Finset
open scoped Classical
namespace HarvestCounterexamples
def coverageHits (T : Finset (Fin 10)) : Prop :=
  ∀ E ∈ coverageFamily, (T ∩ E).Nonempty
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_lower : ∀ T : Finset (Fin 10), coverageHits T → 3 ≤ T.card := by
  unfold coverageHits
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_profile :
    coverageFamily.card = 6 ∧ (∀ E ∈ coverageFamily, E.card = 3) ∧
    finset_transversal_number coverageFamily = 3 := by
  refine ⟨by decide,by decide,?_⟩
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 10), coverageHits T ∧ T.card = k}
  change sInf S = 3
  have hm : 3 ∈ S := ⟨{0,3,4}, by unfold coverageHits; decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hm)
  have hh := Nat.sInf_mem ⟨3,hm⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact coverage_lower T hits
def retained : Finset (Finset (Fin 10)) := {{2,4,6},{4,6,9},{0,4,6}}
theorem retained_profile : retained ⊆ coverageFamily ∧ retained.card = 3 ∧
    ∀ Q : Finset (Fin 10), coverEvent Q ↔ ∀ E ∈ retained, (Q ∩ E).Nonempty := by
  refine ⟨by decide,by decide,?_⟩
  intro Q
  simp [retained,coverEvent, and_assoc]
end HarvestCounterexamples

open Finset HarvestCounterexamples in
open scoped Classical in
theorem uniform_transversal_retained_rows_poisson_counterexample_profile :
    coverageFamily.card = 6 ∧ (∀ E ∈ coverageFamily, E.card = 3) ∧
    finset_transversal_number coverageFamily = 3 ∧ retained ⊆ coverageFamily ∧ retained.card = 3 ∧
    ∀ Q : Finset (Fin 10), coverEvent Q ↔ ∀ E ∈ retained, (Q ∩ E).Nonempty := by
  obtain ⟨h₁,h₂,h₃⟩ := HarvestCounterexamples.coverage_profile
  obtain ⟨h₄,h₅,h₆⟩ := HarvestCounterexamples.retained_profile
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
