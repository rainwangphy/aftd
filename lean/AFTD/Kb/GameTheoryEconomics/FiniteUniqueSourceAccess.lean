import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.FiniteColumnSwitchImprovement

/-!
# finite_unique_source_access

Topic: fair_division   Node: 165d0a0bcfe5

Provenance: helper lemma. OP-7, conditions for a minimal counterexample. Compare the earlier two-good permutation argument for a universal bottom pair and https://hexagonmath.org/2612.11073v1 for the four-good universal boundary. The four-agent free observer guarantee is reported in https://github.com/Nara3544/efx-four-agents-ten-goods/tree/23d62ec14b24c944cd5ac5bab038f9ee4cdbd84b/bottom-layer .

In a finite real matrix admitting no permutation weakly improving every diagonal and strictly improving one, suppose every column other than c is strictly envied. Then c is unenvied, and for each row r some permutation gives r column c while weakly improving all other rows.
-/

open Finset

theorem finite_unique_source_access {α : Type*} [Fintype α] [DecidableEq α]
    (W : α → α → ℝ) (c : α)
    (hn : ∀ q : Equiv.Perm α, (∀ i, W i i ≤ W i (q i)) → (∃ i, W i i < W i (q i)) → False)
    (he : ∀ j, j ≠ c → ∃ i, W i i < W i j) :
    (∀ i, W i c ≤ W i i) ∧
    ∀ r, ∃ q : Equiv.Perm α, q r = c ∧ ∀ i, i ≠ r → W i i ≤ W i (q i) := by
  let _ : Nonempty α := ⟨c⟩
  constructor
  · intro i
    by_contra! h
    obtain ⟨q,hq,hk⟩ := finite_envy_cycle_improvement W (fun j => by
      by_cases hj : j = c
      · subst j; exact ⟨i,h⟩
      exact he j hj)
    exact hn q hq hk
  intro r
  by_cases h : r = c
  · exact ⟨Equiv.refl _,h,fun _ _ => le_rfl⟩
  let a (i : α) := if i = r then W i i + 1 else W i i - 1
  obtain ⟨q,hq,hk⟩|⟨q,hq,_⟩ := finite_column_switch_improvement W c a he
    ⟨r,h,by simp [a]⟩
  · exact (hn q hq hk).elim
  have only (i) (hi : q i = c) : i = r := by
    by_contra h'
    have hle := hq i
    rw [if_pos hi,show a i = W i i - 1 by simp [a,h']] at hle
    linarith
  refine ⟨q,?_,fun i hi => ?_⟩
  · rw [← only (q.symm c) (q.apply_symm_apply c),q.apply_symm_apply]
  simpa only [if_neg (mt (only i) hi)] using hq i
