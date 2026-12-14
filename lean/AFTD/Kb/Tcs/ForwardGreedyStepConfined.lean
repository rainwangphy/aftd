import AFTD.Prelude

/-!
# forward_greedy_step_confined

Topic: algorithms   Node: 8d1182ee22ff

Provenance: formalization of a published result. Source: arXiv:2612.08877 Lemma 2.8(i)

Let u, v ≥ 0 with u + v ≤ 1 and y ∈ [-1/2, 1/2]. Then the greedy forward step choice (stepping by v if y ≤ (u - v)/2 and by -u otherwise) is in {v, -u} and keeps the position y + step within [-1/2, 1/2].
-/

/-- Single-step confinement for forward greedy choice in the unit strip (Lemma 2.8(i)). -/
theorem forward_greedy_step_confined (u v y : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) (hy : |y| ≤ 1 / 2) :
    let step := if y ≤ (u - v) / 2 then v else -u
    (step = v ∨ step = -u) ∧ |y + step| ≤ 1 / 2 := by
  dsimp only
  split_ifs with h
  · refine ⟨Or.inl rfl, ?_⟩
    rw [abs_le] at hy ⊢
    constructor <;> linarith
  · refine ⟨Or.inr rfl, ?_⟩
    rw [abs_le] at hy ⊢
    constructor <;> linarith
