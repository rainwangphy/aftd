import AFTD.Prelude

/-!
# involution_principle_reversal

Topic: combinatorics   Node: f48eaf6af368

Provenance: helper lemma. arXiv:2612.39290 Lemma 2.1 (Explicit bijections of Ramanujan congruences based on rank and crank)

Let U be an involution on X, and let V be an involution on a subset dom(V) of X. If the alternating sequence starting at x outside dom(V) first exits dom(V) at step k with element y = (U ∘ V)^k (U x), then traversing the alternating sequence starting at y also takes k steps to exit dom(V) and terminates at the original element x.
-/

/-- Reversal symmetry of the alternating walk. -/
theorem involution_principle_reversal
    {α : Type*}
    (U : α → α) (hU_inv : Function.Involutive U)
    (domV : Set α)
    (V : α → α) (hV_maps : ∀ x ∈ domV, V x ∈ domV) (hV_inv : ∀ x ∈ domV, V (V x) = x)
    (x : α) (hx : x ∉ domV) (k : ℕ)
    (hj : ∀ j < k, (U ∘ V)^[j] (U x) ∈ domV) (hend : (U ∘ V)^[k] (U x) ∉ domV) :
    (∀ j < k, (U ∘ V)^[j] (U ((U ∘ V)^[k] (U x))) ∈ domV) ∧
    (U ∘ V)^[k] (U ((U ∘ V)^[k] (U x))) = x := by
  have _ := hx
  have _ := hend
  have h_U_step : ∀ n, U ((U ∘ V)^[n + 1] (U x)) = V ((U ∘ V)^[n] (U x)) := by
    intro n
    rw [Function.iterate_succ_apply', Function.comp_apply, hU_inv]
  have h_rev : ∀ j ≤ k, (U ∘ V)^[j] (U ((U ∘ V)^[k] (U x))) = U ((U ∘ V)^[k - j] (U x)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hjle
      have hj_lt : j < k := Nat.lt_of_succ_le hjle
      have ih_val := ih (Nat.le_of_lt hj_lt)
      rw [Function.iterate_succ_apply', ih_val]
      have h_sub : k - j = (k - j - 1) + 1 := by omega
      have hm : k - j - 1 < k := by omega
      rw [h_sub, h_U_step]
      dsimp [Function.comp]
      rw [hV_inv _ (hj (k - j - 1) hm)]
      have : k - j - 1 = k - (j + 1) := by omega
      rw [this]
  refine ⟨?_, ?_⟩
  · intro j hj_lt
    rw [h_rev j (Nat.le_of_lt hj_lt)]
    have h_sub : k - j = (k - j - 1) + 1 := by omega
    have hm : k - j - 1 < k := by omega
    rw [h_sub, h_U_step]
    exact hV_maps _ (hj (k - j - 1) hm)
  · have hk := h_rev k le_rfl
    have hzero : k - k = 0 := Nat.sub_self k
    rw [hzero] at hk
    simp only [Function.iterate_zero, id_eq] at hk
    rw [hk, hU_inv]
