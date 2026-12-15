import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.ThreeMassSpringChainPencilDet

/-!
# perfect_cradle_minimum_mass_units_two

Topic: classical_mechanics   Node: bad9ed84bc43

Provenance: formalization of a published result. Source: knowledgebase

For n = 2, the minimum total integer mass among all reflection-symmetric free chains of 3 positive integer masses and 2 positive real spring constants with odd integer frequency gaps is exactly 8.
-/

lemma perfect_cradle_minimum_mass_units_two_m_rev_eq
    (m : Fin 3 → ℕ) (hsm : ∀ i, (fun i => (m i : ℝ)) i.rev = (fun i => (m i : ℝ)) i) : m 2 = m 0 := by
  have h := hsm 0
  have hrev : (0 : Fin 3).rev = 2 := rfl
  rw [hrev] at h
  dsimp at h
  exact_mod_cast h

lemma perfect_cradle_minimum_mass_units_two_k_rev_eq
    (k : Fin 2 → ℝ) (hsk : ∀ i, k i.rev = k i) : k 1 = k 0 := by
  have := hsk 0
  have hrev : (0 : Fin 2).rev = 1 := rfl
  rw [hrev] at this
  exact this

lemma perfect_cradle_minimum_mass_units_two_det_poly (K M0 M1 x : ℝ) :
    (K - x * M0) * ((K + K - x * M1) * (K - x * M0) - K * K) - K * K * (K - x * M0) =
    - x * (M0 * x - K) * (M0 * M1 * x - K * (2 * M0 + M1)) := by
  ring

lemma perfect_cradle_minimum_mass_units_two_mass_relation
    (a b M0 M1 K : ℝ) (ha : 0 < a) (hb : 0 < b) (hm0 : 0 < M0) (hm1 : 0 < M1)
    (h1 : (M0 * a^2 - K) * (M0 * M1 * a^2 - K * (2 * M0 + M1)) = 0)
    (h2 : (M0 * (a + b)^2 - K) * (M0 * M1 * (a + b)^2 - K * (2 * M0 + M1)) = 0) :
    M1 * ((a + b)^2 - a^2) = 2 * M0 * a^2 := by
  have h_ne : a^2 ≠ (a + b)^2 := by
    have : a^2 < (a + b)^2 := by
      have : 0 < 2 * a * b + b^2 := by positivity
      linarith [show (a + b)^2 = a^2 + (2 * a * b + b^2) by ring]
    linarith
  have hswap : M1 * a^2 ≠ (a + b)^2 * (2 * M0 + M1) := by
    have : (a + b)^2 * (2 * M0 + M1) - M1 * a^2 = 2 * M0 * (a + b)^2 + M1 * (2 * a * b + b^2) := by ring
    have hpos1 : 0 < 2 * M0 * (a + b)^2 := by positivity
    have hpos2 : 0 < M1 * (2 * a * b + b^2) := by positivity
    linarith
  cases mul_eq_zero.mp h1 with
  | inl h1a =>
    cases mul_eq_zero.mp h2 with
    | inl h2a =>
      have : M0 * a^2 = M0 * (a + b)^2 := by linarith
      have : a^2 = (a + b)^2 := mul_left_cancel₀ (ne_of_gt hm0) this
      exact False.elim (h_ne this)
    | inr h2b =>
      have hK : K = M0 * a^2 := by linarith
      rw [hK] at h2b
      have : M0 * (M1 * ((a + b)^2 - a^2) - 2 * M0 * a^2) = 0 := by
        calc M0 * (M1 * ((a + b)^2 - a^2) - 2 * M0 * a^2)
          _ = M0 * M1 * (a + b)^2 - M0 * a^2 * (2 * M0 + M1) := by ring
          _ = 0 := h2b
      cases mul_eq_zero.mp this with
      | inl hM0 => exact False.elim ((ne_of_gt hm0) hM0)
      | inr h => linarith
  | inr h1b =>
    cases mul_eq_zero.mp h2 with
    | inl h2a =>
      have hK : K = M0 * (a + b)^2 := by linarith
      rw [hK] at h1b
      have : M0 * (M1 * a^2 - (a + b)^2 * (2 * M0 + M1)) = 0 := by
        calc M0 * (M1 * a^2 - (a + b)^2 * (2 * M0 + M1))
          _ = M0 * M1 * a^2 - M0 * (a + b)^2 * (2 * M0 + M1) := by ring
          _ = 0 := h1b
      cases mul_eq_zero.mp this with
      | inl hM0 => exact False.elim ((ne_of_gt hm0) hM0)
      | inr h =>
        have : M1 * a^2 = (a + b)^2 * (2 * M0 + M1) := by linarith
        exact False.elim (hswap this)
    | inr h2b =>
      have : M0 * M1 * a^2 = M0 * M1 * (a + b)^2 := by linarith
      have hM01 : M0 * M1 ≠ 0 := ne_of_gt (mul_pos hm0 hm1)
      have : a^2 = (a + b)^2 := mul_left_cancel₀ hM01 this
      exact False.elim (h_ne this)

lemma perfect_cradle_minimum_mass_units_two_mass_int_eq (m0 m1 a b : ℕ)
    (h : (m1 : ℝ) * (((a : ℝ) + (b : ℝ))^2 - (a : ℝ)^2) = 2 * (m0 : ℝ) * (a : ℝ)^2) :
    m1 * (2 * a * b + b^2) = 2 * m0 * a^2 := by
  have hR : ((m1 * (2 * a * b + b^2) : ℕ) : ℝ) = ((2 * m0 * a^2 : ℕ) : ℝ) := by
    push_cast
    linear_combination h
  exact_mod_cast hR

lemma perfect_cradle_minimum_mass_units_two_odd_sq_plus_two_mul
    (a b : ℕ) (hb : Odd b) : Odd (2 * a * b + b^2) := by
  have h1 : Even (2 * a * b) := ⟨a * b, by rw [mul_assoc, two_mul]⟩
  have h2 : Odd (b^2) := hb.pow
  exact Even.add_odd h1 h2

lemma perfect_cradle_minimum_mass_units_two_m1_even
    (m0 m1 a b : ℕ) (hb : Odd b)
    (h : m1 * (2 * a * b + b^2) = 2 * m0 * a^2) : Even m1 := by
  have h_odd : Odd (2 * a * b + b^2) := perfect_cradle_minimum_mass_units_two_odd_sq_plus_two_mul a b hb
  have h_even : Even (2 * m0 * a^2) := ⟨m0 * a^2, by ring⟩
  have h_prod_even : Even (m1 * (2 * a * b + b^2)) := by rw [h]; exact h_even
  rcases (Nat.even_mul.mp h_prod_even) with hm1 | h_odd_even
  · exact hm1
  · exfalso
    exact Nat.not_even_iff_odd.mpr h_odd h_odd_even

lemma perfect_cradle_minimum_mass_units_two_not_pair_one_four
    (a b : ℕ) (ha : Odd a)
    (h : 4 * (2 * a * b + b^2) = 2 * 1 * a^2) : False := by
  have h2 : 2 * (2 * (2 * a * b + b^2)) = 2 * a^2 := by
    calc 2 * (2 * (2 * a * b + b^2)) = 4 * (2 * a * b + b^2) := by ring
    _ = 2 * 1 * a^2 := h
    _ = 2 * a^2 := by ring
  have h3 : 2 * (2 * a * b + b^2) = a^2 := Nat.eq_of_mul_eq_mul_left zero_lt_two h2
  have h_even : Even (a^2) := ⟨2 * a * b + b^2, by omega⟩
  have h_odd : Odd (a^2) := ha.pow
  exact Nat.not_even_iff_odd.mpr h_odd h_even

lemma perfect_cradle_minimum_mass_units_two_not_pair_two_two
    (a b : ℕ) (hb : Odd b)
    (h : 2 * (2 * a * b + b^2) = 2 * 2 * a^2) : False := by
  have h2 : 2 * (2 * a * b + b^2) = 2 * (2 * a^2) := by
    calc 2 * (2 * a * b + b^2) = 2 * 2 * a^2 := h
    _ = 2 * (2 * a^2) := by ring
  have h3 : 2 * a * b + b^2 = 2 * a^2 := Nat.eq_of_mul_eq_mul_left zero_lt_two h2
  have h_odd : Odd (2 * a * b + b^2) := perfect_cradle_minimum_mass_units_two_odd_sq_plus_two_mul a b hb
  have h_even : Even (2 * a^2) := ⟨a^2, by rw [two_mul]⟩
  rw [h3] at h_odd
  exact Nat.not_even_iff_odd.mpr h_odd h_even

lemma perfect_cradle_minimum_mass_units_two_not_pair_one_two
    (a b : ℕ) (ha : Odd a) (hb : Odd b)
    (h : 2 * (2 * a * b + b^2) = 2 * 1 * a^2) : False := by
  have h2 : 2 * a * b + b^2 = a^2 := by
    have h2' : 2 * (2 * a * b + b^2) = 2 * a^2 := by
      calc 2 * (2 * a * b + b^2) = 2 * 1 * a^2 := h
      _ = 2 * a^2 := by ring
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2'
  have hc : (a + b)^2 = 2 * a^2 := by
    calc (a + b)^2 = a^2 + (2 * a * b + b^2) := by ring
    _ = a^2 + a^2 := by rw [h2]
    _ = 2 * a^2 := by ring
  have hc_even : Even (a + b) := Odd.add_odd ha hb
  obtain ⟨k, hk⟩ := hc_even
  have hc2 : (a + b)^2 = 2 * (2 * k^2) := by
    calc (a + b)^2 = (k + k)^2 := by rw [hk]
    _ = 2 * (2 * k^2) := by ring
  have h_eq : 2 * a^2 = 2 * (2 * k^2) := by rw [← hc, hc2]
  have ha2_even : a^2 = 2 * k^2 := Nat.eq_of_mul_eq_mul_left zero_lt_two h_eq
  have ha2_is_even : Even (a^2) := ⟨k^2, by rw [ha2_even, two_mul]⟩
  have ha2_is_odd : Odd (a^2) := ha.pow
  exact Nat.not_even_iff_odd.mpr ha2_is_odd ha2_is_even

lemma perfect_cradle_minimum_mass_units_two_lower_bound_of_eq
    (m0 m1 a b : ℕ) (hm0 : 0 < m0) (hm1 : 0 < m1)
    (ha : Odd a) (hb : Odd b)
    (h : m1 * (2 * a * b + b^2) = 2 * m0 * a^2) : 8 ≤ 2 * m0 + m1 := by
  by_contra! hlt
  have heven : Even m1 := perfect_cradle_minimum_mass_units_two_m1_even m0 m1 a b hb h
  have hm1_ge2 : 2 ≤ m1 := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hm0_le2 : m0 ≤ 2 := by omega
  have hm0_ge1 : 1 ≤ m0 := hm0
  interval_cases m0
  · have hm1_le : m1 ≤ 5 := by omega
    interval_cases m1
    · exact perfect_cradle_minimum_mass_units_two_not_pair_one_two a b ha hb (by simpa using h)
    · obtain ⟨k, hk⟩ := heven; omega
    · exact perfect_cradle_minimum_mass_units_two_not_pair_one_four a b ha (by simpa using h)
    · obtain ⟨k, hk⟩ := heven; omega
  · have hm1_le : m1 ≤ 3 := by omega
    interval_cases m1
    · exact perfect_cradle_minimum_mass_units_two_not_pair_two_two a b hb (by simpa using h)
    · obtain ⟨k, hk⟩ := heven; omega

lemma perfect_cradle_minimum_mass_units_two_det_factor
    (k : Fin 2 → ℝ) (m : Fin 3 → ℕ) (ω : Fin 3 → ℝ)
    (hdet : ∀ (j : Fin 3), (spring_chain_stiffness k - ω j ^ 2 • Matrix.diagonal (fun i => (m i : ℝ))).det = 0)
    (hm2 : m 2 = m 0) (hk1 : k 1 = k 0) (x : ℝ) (hx_pos : 0 < x) (j : Fin 3) (hωj : ω j ^ 2 = x) :
    ((m 0 : ℝ) * x - k 0) * ((m 0 : ℝ) * (m 1 : ℝ) * x - k 0 * (2 * (m 0 : ℝ) + (m 1 : ℝ))) = 0 := by
  have hd := hdet j
  rw [three_mass_spring_chain_pencil_det] at hd
  have hK : k 1 = k 0 := hk1
  have hM2 : (m 2 : ℝ) = (m 0 : ℝ) := by exact_mod_cast hm2
  rw [hωj, hK, hM2] at hd
  have hpoly := perfect_cradle_minimum_mass_units_two_det_poly (k 0) (m 0 : ℝ) (m 1 : ℝ) x
  have hd' : - x * ((m 0 : ℝ) * x - k 0) * ((m 0 : ℝ) * (m 1 : ℝ) * x - k 0 * (2 * (m 0 : ℝ) + (m 1 : ℝ))) = 0 := by
    linarith [hd, hpoly]
  have hnx : -x ≠ 0 := by linarith
  have hprod : (-x) * (((m 0 : ℝ) * x - k 0) * ((m 0 : ℝ) * (m 1 : ℝ) * x - k 0 * (2 * (m 0 : ℝ) + (m 1 : ℝ)))) = 0 := by
    calc (-x) * (((m 0 : ℝ) * x - k 0) * ((m 0 : ℝ) * (m 1 : ℝ) * x - k 0 * (2 * (m 0 : ℝ) + (m 1 : ℝ))))
      _ = - x * ((m 0 : ℝ) * x - k 0) * ((m 0 : ℝ) * (m 1 : ℝ) * x - k 0 * (2 * (m 0 : ℝ) + (m 1 : ℝ))) := by ring
      _ = 0 := hd'
  cases mul_eq_zero.mp hprod with
  | inl hx => exact False.elim (hnx hx)
  | inr h => exact h

/-- The n = 2 case of the minimum integer mass problem: the minimum total mass is 8. -/
theorem perfect_cradle_minimum_mass_units_two :
    (∀ (D : ℕ) (m : Fin 3 → ℕ) (k : Fin 2 → ℝ),
      is_odd_gap_symmetric_spring_chain 2 D (fun i => (m i : ℝ)) k →
      8 ≤ ∑ i, m i) ∧
    ∃ (D : ℕ) (m : Fin 3 → ℕ) (k : Fin 2 → ℝ),
      is_odd_gap_symmetric_spring_chain 2 D (fun i => (m i : ℝ)) k ∧
      (∑ i, m i) = 8 := by
  constructor
  · intro D m k h
    obtain ⟨hm, hk, hsm, hsk, ω, hω0, hdet, hgap⟩ := h
    have hm0_pos : 0 < m 0 := by
      have h0 := hm 0
      dsimp at h0
      exact_mod_cast h0
    have hm1_pos : 0 < m 1 := by
      have h1 := hm 1
      dsimp at h1
      exact_mod_cast h1
    have hm2_eq : m 2 = m 0 := perfect_cradle_minimum_mass_units_two_m_rev_eq m hsm
    have hk1_eq : k 1 = k 0 := perfect_cradle_minimum_mass_units_two_k_rev_eq k hsk
    obtain ⟨a, ha, -, hga⟩ := hgap 0
    obtain ⟨b, hb, -, hgb⟩ := hgap 1
    have h0succ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have h0cast : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have h1succ : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    have h1cast : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    rw [h0succ, h0cast] at hga
    rw [h1succ, h1cast] at hgb
    have hω1 : ω 1 = (a : ℝ) := by linarith [hω0, hga]
    have hω2 : ω 2 = (a : ℝ) + (b : ℝ) := by linarith [hω1, hgb]
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha.pos
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb.pos
    have hM0_pos : (0 : ℝ) < m 0 := by exact_mod_cast hm0_pos
    have hM1_pos : (0 : ℝ) < m 1 := by exact_mod_cast hm1_pos
    have hx1_pos : 0 < (a : ℝ)^2 := by positivity
    have hx2_pos : 0 < ((a : ℝ) + (b : ℝ))^2 := by positivity
    have hω1_sq : ω 1 ^ 2 = (a : ℝ)^2 := by rw [hω1]
    have hω2_sq : ω 2 ^ 2 = ((a : ℝ) + (b : ℝ))^2 := by rw [hω2]
    have hroot1 := perfect_cradle_minimum_mass_units_two_det_factor k m ω hdet hm2_eq hk1_eq
      ((a : ℝ)^2) hx1_pos 1 hω1_sq
    have hroot2 := perfect_cradle_minimum_mass_units_two_det_factor k m ω hdet hm2_eq hk1_eq
      (((a : ℝ) + (b : ℝ))^2) hx2_pos 2 hω2_sq
    have hrel := perfect_cradle_minimum_mass_units_two_mass_relation (a : ℝ) (b : ℝ)
      (m 0 : ℝ) (m 1 : ℝ) (k 0) ha_pos hb_pos hM0_pos hM1_pos hroot1 hroot2
    have hint := perfect_cradle_minimum_mass_units_two_mass_int_eq (m 0) (m 1) a b hrel
    have hbound := perfect_cradle_minimum_mass_units_two_lower_bound_of_eq (m 0) (m 1) a b
      hm0_pos hm1_pos ha hb hint
    rw [Fin.sum_univ_three, hm2_eq]
    omega
  · use 1, ![3, 2, 3], ![3, 3]
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ![0, 1, 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> (dsimp; norm_num)
      · intro i; fin_cases i <;> (dsimp; norm_num)
      · intro i; fin_cases i <;> rfl
      · intro i; fin_cases i <;> rfl
      · rfl
      · intro j
        rw [three_mass_spring_chain_pencil_det]
        fin_cases j <;> (dsimp; ring)
      · intro j
        fin_cases j
        · exact ⟨1, odd_one, le_rfl, by dsimp; ring⟩
        · exact ⟨1, odd_one, le_rfl, by dsimp; ring⟩
    · rw [Fin.sum_univ_three]; rfl
