import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op1056_equal_four_prefix_modular_code

Topic: combinatorics   Node: 9b2f3db11e11

Provenance: helper lemma.

For every alphabet size a at least three, the systematic five-coordinate code with three a-valued prefix coordinates, a sum check modulo 2(a−1), and a weighted check modulo 5(a−1)−1 has minimum distance at least three.
-/

lemma op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist
    (v w : Fin 5 → ℕ) (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : v i ≠ w i) (hj : v j ≠ w j) (hk : v k ≠ w k) :
    2 < hammingDist v w := by
  have hs : ({i, j, k} : Finset (Fin 5)) ⊆ Finset.filter (fun x => v x ≠ w x) Finset.univ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [hi]
    · simp [hj]
    · simp [hk]
  have hcard : ({i, j, k} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro h
      simp only [Finset.mem_singleton] at h
      exact hjk h
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hij rfl
      · exact hik rfl
  have := Finset.card_le_card hs
  rw [hcard] at this
  exact this

lemma op1056_equal_four_prefix_modular_code_not_dvd_2u (u X : ℤ) (hu : 2 ≤ u)
    (hX1 : -u ≤ X) (hX2 : X ≤ u) (hXne : X ≠ 0) :
    ¬ (2 * u ∣ X) := by
  intro ⟨k, hk⟩
  have hk1 : -1 < k := by nlinarith
  have hk2 : k < 1 := by nlinarith
  have : k = 0 := by omega
  subst this
  omega

lemma op1056_equal_four_prefix_modular_code_not_dvd_cX (u X c : ℤ) (hu : 2 ≤ u)
    (hX1 : -u ≤ X) (hX2 : X ≤ u) (hXne : X ≠ 0)
    (hc1 : -3 ≤ c) (hc2 : c ≤ 3) (hcne : c ≠ 0) :
    ¬ (5 * u - 1 ∣ c * X) := by
  intro ⟨k, hk⟩
  have hM : 0 < 5 * u - 1 := by omega
  have h1 : -(5 * u - 1) < c * X := by
    rcases lt_or_gt_of_ne hcne with hc | hc <;> rcases lt_or_gt_of_ne hXne with hX | hX <;> nlinarith
  have h2 : c * X < 5 * u - 1 := by
    rcases lt_or_gt_of_ne hcne with hc | hc <;> rcases lt_or_gt_of_ne hXne with hX | hX <;> nlinarith
  have hk1 : -1 < k := by nlinarith
  have hk2 : k < 1 := by nlinarith
  have : k = 0 := by omega
  subst this
  rcases lt_or_gt_of_ne hcne with hc | hc <;> rcases lt_or_gt_of_ne hXne with hX | hX <;> nlinarith

lemma op1056_equal_four_prefix_modular_code_not_dvd_ku (u : ℤ) (k : ℤ) (hu : 2 ≤ u) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    ¬ (5 * u - 1 ∣ k * u) := by
  rcases hk with rfl | rfl | rfl
  · intro ⟨m, hm⟩
    have hM : 0 < 5 * u - 1 := by omega
    have hm1 : 0 < m := by nlinarith
    have hm2 : m < 1 := by nlinarith
    omega
  · intro ⟨m, hm⟩
    have hM : 0 < 5 * u - 1 := by omega
    have hm1 : 0 < m := by nlinarith
    have hm2 : m < 1 := by nlinarith
    omega
  · intro ⟨m, hm⟩
    have hM : 0 < 5 * u - 1 := by omega
    have hm1 : 1 ≤ m := by nlinarith
    have hm2 : m ≤ 1 := by nlinarith
    have hm : m = 1 := by omega
    subst hm
    omega

lemma op1056_equal_four_prefix_modular_code_not_both_dvd_two_vars (u X Y cX cY : ℤ) (hu : 2 ≤ u)
    (hX1 : -u ≤ X) (hX2 : X ≤ u) (hXne : X ≠ 0)
    (hY1 : -u ≤ Y) (hY2 : Y ≤ u)
    (hcX : cX = 1 ∨ cX = 2 ∨ cX = 3)
    (hcY : cY = 1 ∨ cY = 2 ∨ cY = 3)
    (hcne : cX ≠ cY)
    (hdvd1 : 2 * u ∣ X + Y) :
    ¬ (5 * u - 1 ∣ cX * X + cY * Y) := by
  have sum_cases : X + Y = 0 ∨ (X = u ∧ Y = u) ∨ (X = -u ∧ Y = -u) := by
    rcases hdvd1 with ⟨k, hk⟩
    have : -1 ≤ k := by nlinarith
    have : k ≤ 1 := by nlinarith
    interval_cases k
    · right; right; omega
    · left; omega
    · right; left; omega
  rcases sum_cases with h0 | ⟨hXu, hYu⟩ | ⟨hXu, hYu⟩
  · have hY : Y = -X := by omega
    rw [hY]
    have heq : cX * X + cY * -X = (cX - cY) * X := by ring
    rw [heq]
    apply op1056_equal_four_prefix_modular_code_not_dvd_cX u X (cX - cY) hu hX1 hX2 hXne
    · omega
    · omega
    · omega
  · rw [hXu, hYu]
    have heq : cX * u + cY * u = (cX + cY) * u := by ring
    rw [heq]
    apply op1056_equal_four_prefix_modular_code_not_dvd_ku u (cX + cY) hu
    omega
  · rw [hXu, hYu]
    have heq : cX * -u + cY * -u = -((cX + cY) * u) := by ring
    rw [heq, dvd_neg]
    apply op1056_equal_four_prefix_modular_code_not_dvd_ku u (cX + cY) hu
    omega

lemma op1056_equal_four_prefix_modular_code_check3_dvd (a x y z x' y' z' : ℕ) (ha : 3 ≤ a)
    (h3 : (x + y + z) % (2 * (a - 1)) = (x' + y' + z') % (2 * (a - 1))) :
    2 * ((a : ℤ) - 1) ∣ ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') := by
  have hdvd : ((2 * (a - 1) : ℕ) : ℤ) ∣ ((x + y + z : ℕ) : ℤ) - ((x' + y' + z' : ℕ) : ℤ) := by
    have : (x' + y' + z') ≡ (x + y + z) [MOD 2 * (a - 1)] := h3.symm
    exact Nat.modEq_iff_dvd.mp this
  have hM : ((2 * (a - 1) : ℕ) : ℤ) = 2 * ((a : ℤ) - 1) := by omega
  have hdiff : ((x + y + z : ℕ) : ℤ) - ((x' + y' + z' : ℕ) : ℤ) =
      ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') := by
    push_cast; ring
  rw [hM, hdiff] at hdvd
  exact hdvd

lemma op1056_equal_four_prefix_modular_code_check4_dvd (a x y z x' y' z' : ℕ) (ha : 3 ≤ a)
    (h4 : (x + 2 * y + 3 * z) % (5 * (a - 1) - 1) = (x' + 2 * y' + 3 * z') % (5 * (a - 1) - 1)) :
    5 * ((a : ℤ) - 1) - 1 ∣ ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') := by
  have hdvd : ((5 * (a - 1) - 1 : ℕ) : ℤ) ∣ ((x + 2 * y + 3 * z : ℕ) : ℤ) - ((x' + 2 * y' + 3 * z') : ℤ) := by
    have : (x' + 2 * y' + 3 * z') ≡ (x + 2 * y + 3 * z) [MOD 5 * (a - 1) - 1] := h4.symm
    exact Nat.modEq_iff_dvd.mp this
  have hM : ((5 * (a - 1) - 1 : ℕ) : ℤ) = 5 * ((a : ℤ) - 1) - 1 := by omega
  have hdiff : ((x + 2 * y + 3 * z : ℕ) : ℤ) - ((x' + 2 * y' + 3 * z') : ℤ) =
      ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') := by
    push_cast; ring
  rw [hM, hdiff] at hdvd
  exact hdvd

theorem op1056_equal_four_prefix_modular_code (a : ℕ) (ha : 3 ≤ a) :
    ∀ x y z x' y' z' : ℕ,
      x < a → y < a → z < a → x' < a → y' < a → z' < a →
      (x, y, z) ≠ (x', y', z') →
      2 < hammingDist
        (![x, y, z, (x+y+z) % (2*(a-1)), (x+2*y+3*z) % (5*(a-1)-1)] : Fin 5 → ℕ)
        (![x', y', z', (x'+y'+z') % (2*(a-1)), (x'+2*y'+3*z') % (5*(a-1)-1)] : Fin 5 → ℕ) := by
  intro x y z x' y' z' hx hy hz hx' hy' hz' hne
  set v : Fin 5 → ℕ := ![x, y, z, (x+y+z) % (2*(a-1)), (x+2*y+3*z) % (5*(a-1)-1)]
  set w : Fin 5 → ℕ := ![x', y', z', (x'+y'+z') % (2*(a-1)), (x'+2*y'+3*z') % (5*(a-1)-1)]
  have hu : 2 ≤ (a : ℤ) - 1 := by omega
  have hX1 : -((a : ℤ) - 1) ≤ (x : ℤ) - x' := by omega
  have hX2 : (x : ℤ) - x' ≤ (a : ℤ) - 1 := by omega
  have hY1 : -((a : ℤ) - 1) ≤ (y : ℤ) - y' := by omega
  have hY2 : (y : ℤ) - y' ≤ (a : ℤ) - 1 := by omega
  have hZ1 : -((a : ℤ) - 1) ≤ (z : ℤ) - z' := by omega
  have hZ2 : (z : ℤ) - z' ≤ (a : ℤ) - 1 := by omega
  by_cases ex : x = x' <;> by_cases ey : y = y' <;> by_cases ez : z = z'
  · exfalso; exact hne (by rw [ex, ey, ez])
  · have hZne : (z : ℤ) - z' ≠ 0 := by omega
    have hv3 : v 3 ≠ w 3 := by
      intro h3
      have hd := op1056_equal_four_prefix_modular_code_check3_dvd a x y z x' y' z' ha h3
      have : ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') = (z : ℤ) - z' := by omega
      rw [this] at hd
      exact op1056_equal_four_prefix_modular_code_not_dvd_2u ((a : ℤ) - 1) ((z : ℤ) - z') hu hZ1 hZ2 hZne hd
    have hv4 : v 4 ≠ w 4 := by
      intro h4
      have hd := op1056_equal_four_prefix_modular_code_check4_dvd a x y z x' y' z' ha h4
      have : ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') = 3 * ((z : ℤ) - z') := by omega
      rw [this] at hd
      exact op1056_equal_four_prefix_modular_code_not_dvd_cX ((a : ℤ) - 1) ((z : ℤ) - z') 3 hu hZ1 hZ2 hZne (by omega) (by omega) (by omega) hd
    exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 2 3 4 (by decide) (by decide) (by decide) ez hv3 hv4
  · have hYne : (y : ℤ) - y' ≠ 0 := by omega
    have hv3 : v 3 ≠ w 3 := by
      intro h3
      have hd := op1056_equal_four_prefix_modular_code_check3_dvd a x y z x' y' z' ha h3
      have : ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') = (y : ℤ) - y' := by omega
      rw [this] at hd
      exact op1056_equal_four_prefix_modular_code_not_dvd_2u ((a : ℤ) - 1) ((y : ℤ) - y') hu hY1 hY2 hYne hd
    have hv4 : v 4 ≠ w 4 := by
      intro h4
      have hd := op1056_equal_four_prefix_modular_code_check4_dvd a x y z x' y' z' ha h4
      have : ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') = 2 * ((y : ℤ) - y') := by omega
      rw [this] at hd
      exact op1056_equal_four_prefix_modular_code_not_dvd_cX ((a : ℤ) - 1) ((y : ℤ) - y') 2 hu hY1 hY2 hYne (by omega) (by omega) (by omega) hd
    exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 1 3 4 (by decide) (by decide) (by decide) ey hv3 hv4
  · have hYne : (y : ℤ) - y' ≠ 0 := by omega
    have hv4 : v 3 = w 3 → v 4 ≠ w 4 := by
      intro h3 h4
      have hd3 := op1056_equal_four_prefix_modular_code_check3_dvd a x y z x' y' z' ha h3
      have hdiff3 : ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') =
          ((y : ℤ) - y') + ((z : ℤ) - z') := by omega
      rw [hdiff3] at hd3
      have hnot := op1056_equal_four_prefix_modular_code_not_both_dvd_two_vars ((a : ℤ) - 1) ((y : ℤ) - y') ((z : ℤ) - z') 2 3
        hu hY1 hY2 hYne hZ1 hZ2 (by omega) (by omega) (by omega) hd3
      have hd4 := op1056_equal_four_prefix_modular_code_check4_dvd a x y z x' y' z' ha h4
      have hdiff4 : ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') =
          2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') := by omega
      rw [hdiff4] at hd4
      exact hnot hd4
    by_cases h3 : v 3 = w 3
    · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 1 2 4 (by decide) (by decide) (by decide) ey ez (hv4 h3)
    · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 1 2 3 (by decide) (by decide) (by decide) ey ez h3
  · have hXne : (x : ℤ) - x' ≠ 0 := by omega
    have hv3 : v 3 ≠ w 3 := by
      intro h3
      have hd := op1056_equal_four_prefix_modular_code_check3_dvd a x y z x' y' z' ha h3
      have : ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') = (x : ℤ) - x' := by omega
      rw [this] at hd
      exact op1056_equal_four_prefix_modular_code_not_dvd_2u ((a : ℤ) - 1) ((x : ℤ) - x') hu hX1 hX2 hXne hd
    have hv4 : v 4 ≠ w 4 := by
      intro h4
      have hd := op1056_equal_four_prefix_modular_code_check4_dvd a x y z x' y' z' ha h4
      have : ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') = 1 * ((x : ℤ) - x') := by omega
      rw [this] at hd
      exact op1056_equal_four_prefix_modular_code_not_dvd_cX ((a : ℤ) - 1) ((x : ℤ) - x') 1 hu hX1 hX2 hXne (by omega) (by omega) (by omega) hd
    exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 0 3 4 (by decide) (by decide) (by decide) ex hv3 hv4
  · have hXne : (x : ℤ) - x' ≠ 0 := by omega
    have hv4 : v 3 = w 3 → v 4 ≠ w 4 := by
      intro h3 h4
      have hd3 := op1056_equal_four_prefix_modular_code_check3_dvd a x y z x' y' z' ha h3
      have hdiff3 : ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') =
          ((x : ℤ) - x') + ((z : ℤ) - z') := by omega
      rw [hdiff3] at hd3
      have hnot := op1056_equal_four_prefix_modular_code_not_both_dvd_two_vars ((a : ℤ) - 1) ((x : ℤ) - x') ((z : ℤ) - z') 1 3
        hu hX1 hX2 hXne hZ1 hZ2 (by omega) (by omega) (by omega) hd3
      have hd4 := op1056_equal_four_prefix_modular_code_check4_dvd a x y z x' y' z' ha h4
      have hdiff4 : ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') =
          1 * ((x : ℤ) - x') + 3 * ((z : ℤ) - z') := by omega
      rw [hdiff4] at hd4
      exact hnot hd4
    by_cases h3 : v 3 = w 3
    · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 0 2 4 (by decide) (by decide) (by decide) ex ez (hv4 h3)
    · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 0 2 3 (by decide) (by decide) (by decide) ex ez h3
  · have hXne : (x : ℤ) - x' ≠ 0 := by omega
    have hv4 : v 3 = w 3 → v 4 ≠ w 4 := by
      intro h3 h4
      have hd3 := op1056_equal_four_prefix_modular_code_check3_dvd a x y z x' y' z' ha h3
      have hdiff3 : ((x : ℤ) - x') + ((y : ℤ) - y') + ((z : ℤ) - z') =
          ((x : ℤ) - x') + ((y : ℤ) - y') := by omega
      rw [hdiff3] at hd3
      have hnot := op1056_equal_four_prefix_modular_code_not_both_dvd_two_vars ((a : ℤ) - 1) ((x : ℤ) - x') ((y : ℤ) - y') 1 2
        hu hX1 hX2 hXne hY1 hY2 (by omega) (by omega) (by omega) hd3
      have hd4 := op1056_equal_four_prefix_modular_code_check4_dvd a x y z x' y' z' ha h4
      have hdiff4 : ((x : ℤ) - x') + 2 * ((y : ℤ) - y') + 3 * ((z : ℤ) - z') =
          1 * ((x : ℤ) - x') + 2 * ((y : ℤ) - y') := by omega
      rw [hdiff4] at hd4
      exact hnot hd4
    by_cases h3 : v 3 = w 3
    · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 0 1 4 (by decide) (by decide) (by decide) ex ey (hv4 h3)
    · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 0 1 3 (by decide) (by decide) (by decide) ex ey h3
  · exact op1056_equal_four_prefix_modular_code_three_diff_lt_hammingDist v w 0 1 2 (by decide) (by decide) (by decide) ex ey ez
