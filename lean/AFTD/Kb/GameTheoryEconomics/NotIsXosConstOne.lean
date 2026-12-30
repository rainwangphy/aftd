import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsXos

/-!
# not_is_xos_const_one

Topic: fair_division   Node: 5b7a80ad51fc

Provenance: helper lemma. folklore

The constant valuation equal to 1 is not XOS, because every XOS valuation vanishes on the empty set.
-/

/-- The constant one valuation is not XOS. -/
lemma not_is_xos_const_one {M : Type} [Fintype M] : ¬ is_xos (fun (_ : Finset M) => (1 : ℝ)) := by
  intro h
  rcases h with ⟨W, hWne, hWnonneg, hW⟩
  have h_empty := (hW ∅).2
  rcases h_empty with ⟨w, hw, hw_eq⟩
  simp only [Finset.sum_empty] at hw_eq
  norm_num at hw_eq
