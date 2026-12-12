import AFTD.Prelude
import AFTD.Kb.Tcs.DiscreteExponentialDawsonSankoffCoefficientPos

/-!
# discrete_exponential_dawson_sankoff

Topic: approximation   Node: 4b272618d128

Provenance: helper lemma. arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Lemma 2.3, inequality (10), serving Theorem 1.1 (PR-2578)

For real 0 < r < 1, an integer s ≥ 1 and every natural number c, A_s c − B_s c(c−1) ≤ 1 − r^c, where B_s = (1 − (s+1) r^s + s r^(s+1)) / (s(s+1)) and A_s = (1 − r^s)/s + (s−1) B_s.
-/

theorem discrete_exponential_dawson_sankoff (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℕ) (hs : 1 ≤ s) (c : ℕ) :
    ((1 - r ^ s) / (s : ℝ) + ((s : ℝ) - 1) * ((1 - ((s : ℝ) + 1) * r ^ s + (s : ℝ) * r ^ (s + 1)) / ((s : ℝ) * ((s : ℝ) + 1)))) * (c : ℝ)
      - ((1 - ((s : ℝ) + 1) * r ^ s + (s : ℝ) * r ^ (s + 1)) / ((s : ℝ) * ((s : ℝ) + 1))) * ((c : ℝ) * ((c : ℝ) - 1))
      ≤ 1 - r ^ c := by
  have ht : 0 < 1 - r := by linarith
  have hP : ∀ k : ℕ, r ^ k * (2 + 2 * (k : ℝ) * (1 - r) + (k : ℝ) * ((k : ℝ) + 1) * (1 - r) ^ 2) ≤ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : 0 ≤ r ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - r) ^ 3) := by positivity
      have key : r ^ (k + 1) * (2 + 2 * ((k + 1 : ℕ) : ℝ) * (1 - r) + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * (1 - r) ^ 2)
          = r ^ k * (2 + 2 * (k : ℝ) * (1 - r) + (k : ℝ) * ((k : ℝ) + 1) * (1 - r) ^ 2)
            - r ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - r) ^ 3) := by
        push_cast; ring
      rw [key]; linarith
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = (1 - r ^ k) / (k : ℝ) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k : ℕ, 1 ≤ k → u (k + 1) - u (k + 1 + 1) ≤ u k - u (k + 1) := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hk0 : (k : ℝ) ≠ 0 := hk'.ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have e : (u k - u (k + 1)) - (u (k + 1) - u (k + 1 + 1))
        = (2 - r ^ k * (2 + 2 * (k : ℝ) * (1 - r) + (k : ℝ) * ((k : ℝ) + 1) * (1 - r) ^ 2))
          / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) := by
      rw [hu k, hu (k + 1), hu (k + 1 + 1)]
      push_cast
      field_simp
      ring
    have h0 : 0 ≤ (u k - u (k + 1)) - (u (k + 1) - u (k + 1 + 1)) := by
      rw [e]; exact div_nonneg (by linarith [hP k]) (by positivity)
    linarith
  have hanti : ∀ k j : ℕ, 1 ≤ k → u (k + j) - u (k + j + 1) ≤ u k - u (k + 1) := by
    intro k j hk
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hstep (k + j) (by omega)
      exact le_trans h ih
  have hup : ∀ j : ℕ, u s - ((j : ℝ) + 1) * (u s - u (s + 1)) ≤ u (s + 1 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hanti s (j + 1) hs
      have e1 : s + (j + 1) = s + 1 + j := by omega
      have e2 : s + (j + 1) + 1 = s + 1 + (j + 1) := by omega
      rw [e2, e1] at h
      push_cast
      linarith
  have hdown : ∀ j k : ℕ, 1 ≤ k → k + j = s → u s + (j : ℝ) * (u s - u (s + 1)) ≤ u k := by
    intro j
    induction j with
    | zero =>
      intro k hk h
      have : k = s := by omega
      subst this
      simp
    | succ j ih =>
      intro k hk h
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := hanti k (j + 1) hk
      rw [h] at h2
      push_cast
      linarith
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hB : (1 - ((s : ℝ) + 1) * r ^ s + (s : ℝ) * r ^ (s + 1)) / ((s : ℝ) * ((s : ℝ) + 1)) = u s - u (s + 1) := by
    have h1 : (s : ℝ) ≠ 0 := hs'.ne'
    have h2 : (s : ℝ) + 1 ≠ 0 := by positivity
    rw [hu s, hu (s + 1)]
    push_cast
    field_simp
    ring
  rw [hB, ← hu s]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hcu : 1 - r ^ c = (c : ℝ) * u c := by
    rw [hu c]; field_simp
  have key : u s - ((c : ℝ) - (s : ℝ)) * (u s - u (s + 1)) ≤ u c := by
    rcases le_or_gt c s with h | h
    · have h1 := hdown (s - c) c hc (by omega)
      rw [Nat.cast_sub h] at h1
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, c = s + 1 + j := ⟨c - s - 1, by omega⟩
      have h1 := hup j
      push_cast
      linarith
  rw [hcu]
  have h3 := mul_le_mul_of_nonneg_left key hc'.le
  nlinarith [h3]
