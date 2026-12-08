import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePrefixCodeReservesLastDescent
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_free_descent_code_property

Topic: combinatorics   Node: 51b03e5f4676

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

A single prefix-free code on rises, shallow-paid descents and free descents assigns each deep target a word beginning at a nonfinal free descent in its latest witness interval.
-/

noncomputable def recaman_free_descent_code_property : Prop := by
  classical
  exact ∃ C : Set (List (Option Bool)), (∀ x∈C, ∀ y∈C, x <+: y → x=y) ∧
    ∀ (N : ℕ) (u : Fin (N+1) → ℤ), finite_walk N u →
      let F := finite_walk_down_steps u \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)
      let letter : ℕ → Option Bool := fun j => if h : j< N then
        (if (⟨j,h⟩ : Fin N)∈F then none else some (decide (u (⟨j,h⟩ : Fin N).succ=u (⟨j,h⟩ : Fin N).castSucc+1))) else none
      ∀ t∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u,
        ∃ d∈F, ∃ e∈F, d< e ∧ e< t ∧ (∀ s, finite_walk_witness u s t → s≤ d.castSucc) ∧
          RecamanGapCode.piece letter d.val t.val∈C
