import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWMax
import AFTD.Kb.Tcs.RecamanWitnessDescentFourThirds
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkId

/-!
# recaman_w_max_seven_mul_le_four_mul

Topic: combinatorics   Node: 9aeb991dd8d7

Provenance: helper lemma. scout/2612-03291-recam-an-s-sequence-at-high-altitude.md

For every natural number N, 7 times the maximum number of witnessed up-steps W_max(N) is at most 4 times N, as a consequence of the four-thirds witness-descent bound.
-/

/-- The maximum witness count satisfies 7 * W_max(N) ≤ 4 * N. -/
theorem recaman_w_max_seven_mul_le_four_mul (N : ℕ) :
    7 * recaman_w_max N ≤ 4 * N := by
  have hne : { (finite_walk_witnessed_up_steps u).card |
      (u : Fin (N + 1) → ℤ) (_ : u 0 = 0) (_ : finite_walk N u) }.Nonempty :=
    ⟨_, ⟨fun i => (i.val : ℤ), rfl, finite_walk_id N, rfl⟩⟩
  have hbdd : BddAbove { (finite_walk_witnessed_up_steps u).card |
      (u : Fin (N + 1) → ℤ) (_ : u 0 = 0) (_ : finite_walk N u) } := by
    use N
    rintro x ⟨u, -, -, rfl⟩
    have : (finite_walk_witnessed_up_steps u).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    simpa using this
  have hmem : recaman_w_max N ∈ { (finite_walk_witnessed_up_steps u).card |
      (u : Fin (N + 1) → ℤ) (_ : u 0 = 0) (_ : finite_walk N u) } :=
    Nat.sSup_mem hne hbdd
  rcases hmem with ⟨u, -, hu, heq⟩
  rw [← heq]
  have hdisj : Disjoint (finite_walk_witnessed_up_steps u) (finite_walk_down_steps u) := by
    rw [Finset.disjoint_left]
    intro t ht hd
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter] at ht
    simp only [finite_walk_down_steps, Finset.mem_filter] at hd
    have h1 := ht.2.1
    have h2 := hd.2
    omega
  have hle : (finite_walk_witnessed_up_steps u).card + (finite_walk_down_steps u).card ≤ N := by
    have hcard : (finite_walk_witnessed_up_steps u ∪ finite_walk_down_steps u).card ≤ N := by
      have := (finite_walk_witnessed_up_steps u ∪ finite_walk_down_steps u).card_le_univ
      simpa using this
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    exact hcard
  have hfour_thirds := recaman_witness_descent_four_thirds N u hu
  omega
