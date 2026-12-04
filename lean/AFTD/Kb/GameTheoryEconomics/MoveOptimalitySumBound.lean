import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MoveOptimalityRatioLe

/-!
# move_optimality_sum_bound

Topic: fair_division   Node: 02268b029193

Provenance: helper lemma. arXiv:2612.02868 Lemma 3.2

Let S be a finite set with an element gmax maximizing a real function vi over S, and let vj be a function summing to B > 0 on S. If for all g in S, vi(g) / A ≤ (vj(g) / B) * (1 + vi(gmax) / A) for A > 0, then the sum of vi over S \ {gmax} is at most A.
-/

/-- Summing the move-optimality bounds over the donor bundle gives the EF1 bound for removing the max good. -/
lemma move_optimality_sum_bound {G : Type*} [DecidableEq G]
    (S : Finset G) (gmax : G) (hgmax : gmax ∈ S)
    (vi vj : G → ℝ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hBsum : ∑ g ∈ S, vj g = B)
    (hmax : ∀ g ∈ S, vi g ≤ vi gmax)
    (hbound : ∀ g ∈ S, vi g / A ≤ (vj g / B) * (1 + vi gmax / A)) :
    ∑ g ∈ S \ {gmax}, vi g ≤ A := by
  have _ := hmax
  have hsum : ∑ g ∈ S, (vi g / A) ≤ ∑ g ∈ S, ((vj g / B) * (1 + vi gmax / A)) :=
    Finset.sum_le_sum fun g hg => hbound g hg
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, hBsum, div_self (ne_of_gt hB),
      one_mul] at hsum
  have hsub : {gmax} ⊆ S := Finset.singleton_subset_iff.mpr hgmax
  have hsplit : ∑ g ∈ S, vi g = (∑ g ∈ S \ {gmax}, vi g) + vi gmax := by
    have h := (Finset.sum_sdiff hsub (f := vi)).symm
    rw [Finset.sum_singleton] at h
    exact h
  rw [hsplit] at hsum
  have hAne : A ≠ 0 := ne_of_gt hA
  have h4 : ((∑ g ∈ S \ {gmax}, vi g) + vi gmax) / A * A ≤ (1 + vi gmax / A) * A :=
    mul_le_mul_of_nonneg_right hsum (le_of_lt hA)
  rw [div_mul_cancel₀ _ hAne, add_mul, one_mul, div_mul_cancel₀ _ hAne] at h4
  linarith
