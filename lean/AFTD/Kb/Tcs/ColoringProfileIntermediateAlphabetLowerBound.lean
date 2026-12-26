import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileCutComparison
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph

/-!
# coloring_profile_intermediate_alphabet_lower_bound

Topic: information   Node: d987113a36c6

Provenance: helper lemma. step towards coloring_profile_intermediate_alphabet_cut_law

For any real ε > 0, there exists a threshold N ≥ 1 such that for all positive integers q, t, c ≥ 3 in the intermediate alphabet regime (Nq ≤ ct, N c² t ≤ q², and t ≤ Nat.choose q c), every profile F of t rows of size c and every independence radius r satisfies (1-ε)q ≤ B r exp(qr), where B = floor(c²/4)t.
-/

/-- Universal lower bound on the independence radius of any valid coloring profile in the intermediate alphabet regime. -/
theorem coloring_profile_intermediate_alphabet_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ q t c : ℕ, 0 < q → 0 < t → 3 ≤ c → t ≤ Nat.choose q c →
        N * q ≤ c * t → N * c ^ 2 * t ≤ q ^ 2 →
        let B : ℝ := ((c ^ 2 / 4 * t : ℕ) : ℝ)
        ∀ F : Finset (Finset (Fin q)), F.card = t → (∀ I ∈ F, I.card = c) →
          ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph F) r →
          (1 - ε) * q ≤ B * r * Real.exp (q * r) := by
  intro ε hp
  let θ := min (ε/4) 1
  have ht : 0 < θ := lt_min (by positivity) zero_lt_one
  have he : θ ≤ ε/4 := min_le_left _ _
  obtain ⟨n,hn,cmp⟩ := coloring_profile_cut_comparison ε θ ht (min_le_right _ _)
    (by linarith only [hp,he])
  refine ⟨n,hn,?_⟩
  intro q t c hq _ hc _ big small B F ft fc r rad
  by_cases hs : B*r*Real.exp (q*r) ≤ 2*q
  · have k := cmp q t c hq hc big small F ft fc r rad hs 0 le_rfl (by norm_num) (by linarith)
    simp only [sub_zero,one_mul,zero_mul,add_zero] at k
    exact (mul_le_mul_of_nonneg_right (show 1-ε ≤ 1-4*θ by linarith only [he])
      (Nat.cast_nonneg q)).trans k
  · exact (mul_le_mul_of_nonneg_right (show 1-ε ≤ 2 by linarith only [hp])
      (Nat.cast_nonneg q)).trans (le_of_not_ge hs)
