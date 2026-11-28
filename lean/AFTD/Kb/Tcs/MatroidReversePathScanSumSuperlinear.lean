import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matroid_reverse_path_scan_sum_superlinear

Topic: algorithms   Node: c9e98fe50fe9

Provenance: helper lemma. Arithmetic of the reversed-path scan in experiment 44186, related to the frontier scan in arXiv:2611.23624, Algorithm 3.

For every constant C, some r at least three has C times (2r minus one) strictly smaller than the sum, over i from zero to r minus three, of r minus one minus i.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem matroid_reverse_path_scan_sum_superlinear :
    ∀ C : ℕ, ∃ r : ℕ, 3 ≤ r ∧
      C * (2 * r - 1) < ∑ i ∈ Finset.range (r - 2), (r - 1 - i) := by
  intro C
  let r := 8*C+10
  let k := 4*C+4
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hkr : k ≤ r-2 := by dsimp [k,r]; omega
  have hterm : ∀ i ∈ Finset.range k, 4*C+5 ≤ r-1-i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [r,k] at *
    omega
  have h1 : k*(4*C+5) ≤ ∑ i ∈ Finset.range k, (r-1-i) := by
    have hh := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul] using hh
  have h2 : (∑ i ∈ Finset.range k, (r-1-i)) ≤ ∑ i ∈ Finset.range (r-2), (r-1-i) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkr)
    intro i hi hni
    exact Nat.zero_le _
  refine ⟨r,hr,?_⟩
  dsimp [r,k] at *
  have he : 2 * (8*C+10) - 1 = 16*C+19 := by omega
  rw [he]
  nlinarith
