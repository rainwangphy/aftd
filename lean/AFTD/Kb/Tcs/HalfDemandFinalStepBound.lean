import AFTD.Prelude

/-!
# half_demand_final_step_bound

Topic: algorithms   Node: 3108a86cffe7

Provenance: helper lemma. arXiv:2612.08877 Lemma 2.9 proof

For a demand with u, v ≥ 0 satisfying u + v = 1/2, starting from any position y ∈ [-1/2, 1/2] and choosing step = v if y ≤ 0 and step = -u if y > 0 yields a valid step in {v, -u}, an endpoint w = y + step in [-1/2, 1/2], and |(u - v)/2 + w| ≤ 1/4.
-/

/-- Final step bound for demand of size 1/2 showing endpoint confinement and strip offset bound at most 1/4. -/
theorem half_demand_final_step_bound (u v y : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1 / 2) (hy : |y| ≤ 1 / 2) :
    let step := if y ≤ 0 then v else -u
    let x := (u - v) / 2
    let w := y + step
    (step = v ∨ step = -u) ∧ |w| ≤ 1 / 2 ∧ |x + w| ≤ 1 / 4 := by
  dsimp only
  rw [abs_le] at hy
  rcases hy with ⟨hy1, hy2⟩
  split_ifs with h
  · refine ⟨Or.inl rfl, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  · refine ⟨Or.inr rfl, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
