import AFTD.Prelude

/-!
# voronoi_line_group_reply

Topic: combinatorics   Node: fcba55a5c643

Provenance: helper lemma. Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Sections 1–2. Geometric step for the matching response.

Let r i count first-player sites strictly less than 2^i. For any rank j, one real site strictly beats every first-player site on every voter 2^i with r i = j and r (i+1) = r i.
-/

theorem voronoi_line_group_reply (P : Finset ℝ) (r : ℕ → ℕ)
    (hr : ∀ i, r i = (P.filter (fun p => p < (2 : ℝ)^i)).card) (j : ℕ) :
    ∃ q : ℝ, ∀ i : ℕ, r i = j → r i = r (i+1) →
      ∀ p ∈ P, |(2 : ℝ)^i - q| < |(2 : ℝ)^i - p| := by
  by_cases h : ∃ m, r m = j
  · let m := Nat.find h
    have hm : r m = j := Nat.find_spec h
    refine ⟨2^m, fun i hi he p hp => ?_⟩
    have hmi : m ≤ i := Nat.find_min' h hi
    have hle : (2:ℝ)^m ≤ 2^i := pow_le_pow_right₀ (by norm_num) hmi
    have hpos : 0 < (2:ℝ)^m := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    by_cases hpi : p < (2 : ℝ)^(i+1)
    · have hs : P.filter (fun z => z < (2:ℝ)^m) = P.filter (fun z => z < (2:ℝ)^(i+1)) := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.monotone_filter_right _ (fun z _ hz =>
            lt_of_lt_of_le hz (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ i + 1)))
        · rw [← hr, ← hr, ← he, hi, hm]
      have hpm : p ∈ P.filter (fun z => z < (2:ℝ)^m) := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hp,hpi⟩
      exact lt_of_lt_of_le (sub_lt_sub_left (Finset.mem_filter.mp hpm).2 _) (le_abs_self _)
    · rw [pow_succ] at hpi
      apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith
  · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩
