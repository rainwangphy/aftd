import AFTD.Prelude

/-!
# involution_principle_endpoints_ne

Topic: combinatorics   Node: 20262a209dbb

Provenance: helper lemma. arXiv:2612.39290 Lemma 2.1 (Explicit bijections of Ramanujan congruences based on rank and crank)

Let U be a fixed-point-free involution on X, and let V be a fixed-point-free involution on dom(V). If an element x outside dom(V) terminates at (U ∘ V)^k (U x) outside dom(V) with all earlier iterates in dom(V), then this terminating endpoint is distinct from x.
-/

/-- Endpoints of the alternating walk are distinct. -/
theorem involution_principle_endpoints_ne
    {α : Type*}
    (U : α → α) (hU_inv : Function.Involutive U) (hU_fpf : ∀ x, U x ≠ x)
    (domV : Set α)
    (V : α → α) (hV_maps : ∀ x ∈ domV, V x ∈ domV) (hV_inv : ∀ x ∈ domV, V (V x) = x)
    (hV_fpf : ∀ x ∈ domV, V x ≠ x)
    (x : α) (hx : x ∉ domV) (k : ℕ)
    (hj : ∀ j < k, (U ∘ V)^[j] (U x) ∈ domV) (hend : (U ∘ V)^[k] (U x) ∉ domV) :
    (U ∘ V)^[k] (U x) ≠ x := by
  have _ := hV_maps
  have _ := hx
  have _ := hend
  intro h_eq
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
  have h_rev' : ∀ j ≤ k, (U ∘ V)^[j] (U x) = U ((U ∘ V)^[k - j] (U x)) := by
    intro j hj_le
    have hj_spec := h_rev j hj_le
    rw [h_eq] at hj_spec
    exact hj_spec
  rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have hm : m ≤ 2 * m := by omega
    have hspec := h_rev' m hm
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hspec
    exact hU_fpf _ hspec.symm
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hm1 : m + 1 ≤ 2 * m + 1 := by omega
    have hspec := h_rev' (m + 1) hm1
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub] at hspec
    have hiter : (U ∘ V)^[m + 1] (U x) = U (V ((U ∘ V)^[m] (U x))) := by
      rw [Function.iterate_succ_apply', Function.comp_apply]
    rw [hiter] at hspec
    have hV_fix : V ((U ∘ V)^[m] (U x)) = (U ∘ V)^[m] (U x) :=
      hU_inv.injective hspec
    have hm_lt : m < 2 * m + 1 := by omega
    have hmem : (U ∘ V)^[m] (U x) ∈ domV := hj m hm_lt
    exact hV_fpf _ hmem hV_fix
