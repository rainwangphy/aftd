import AFTD.Prelude
import AFTD.Kb.Tcs.ShortlistAdvice
import AFTD.Kb.Tcs.ShortlistAdviceIsCorrect

/-!
# shortlist_advice_witness

Topic: online_algorithms   Node: b942b4369752

Provenance: helper lemma. arXiv:2612.14669

There exists shortlist advice adv : ShortlistAdvice 2 1 such that shortlist_advice_is_correct adv holds for the value function on Fin 2 assigning 2 to 0 and 1 to 1.
-/

/-- Sanity witness: an instance of shortlist advice on 2 candidates with list size 1 satisfied by values 2 and 1. -/
theorem shortlist_advice_witness : ∃ (adv : ShortlistAdvice 2 1),
    shortlist_advice_is_correct adv (fun (i : Fin 2) => if i = (0 : Fin 2) then (2 : ℝ) else (1 : ℝ)) := by
  refine ⟨⟨0, {1}, by simp, by simp, 2, 1, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · simp
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp
  · refine ⟨1, by simp, by simp, ?_⟩
    intro i hi hib
    fin_cases i
    · exact absurd rfl hi
    · simp at hib
