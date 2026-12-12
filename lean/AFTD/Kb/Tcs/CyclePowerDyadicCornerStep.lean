import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_corner_step

Topic: combinatorics   Node: 77606f857a66

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let D = 2^(j+3) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let i <= j+1 and suppose the class rooted at p + 2^i contains its corners: the offsets 2^l - 1 for all l <= i. Suppose a class rooted at W, different from the class at p + 2^i, owns the rank-(i+1) pair whose left vertex is p + 2^(i+1): for some b0 < 2^(i+1) with W + b0 = p + 2^(i+1) it contains the offsets b0 and b0 + D - 2^(i+1). Then the class rooted at p + 2^(i+1) contains the offsets D - 2^i - 1 and 2^i - 1. (No full class is assumed.)
-/

theorem cycle_power_dyadic_corner_step (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (i : ℕ) (hi : i ≤ j+1)
    (hN : ∀ l, l ≤ i → x (p + ((2^i : ℕ) : ℤ)) (2^l - 1) = true)
    (W : ℤ) (b0 : ℕ) (hb0 : b0 < 2^(i+1)) (hWv : W + (b0 : ℤ) = p + ((2^(i+1) : ℕ) : ℤ))
    (hW1 : x W b0 = true) (hW2 : x W (b0 + 2^(j+3) - 2^(i+1)) = true)
    (hWne : W ≠ p + ((2^i : ℕ) : ℤ)) :
    x (p + ((2^(i+1) : ℕ) : ℤ)) (2^(j+3) - 2^i - 1) = true ∧
      x (p + ((2^(i+1) : ℕ) : ℤ)) (2^i - 1) = true := by
  have hparA := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1)) =>
    cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega) (x q) (htight q) a ha
  simp only [Nat.add_sub_cancel] at hparA
  have hpar := fun (k : ℕ) (hk : k + 1 < j + 3) (q : ℤ) (a : ℕ) (ha : a < 2^(k+1)) =>
    cycle_power_dyadic_tight_class_parent (j+3) (k+1) (by omega) hk (x q) (htight q) a ha
  simp only [Nat.add_sub_cancel] at hpar
  have hNi := hN i le_rfl
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^i := ⟨_, rfl⟩
  have hI : 2^(i+1) = 2*E := by rw [hE]; ring
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_two_pow
  have hED : 2*E ≤ 2^(j+2) := by
    rw [← hI]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : (2:ℕ)^(j+3) = 2*2^(j+2) := by ring
  rw [← hE] at hparA hNi hWne ⊢
  obtain ⟨b, hb, hu1, hu2⟩ := hcover (2^(j+3) - E - 1) (by omega) (by omega)
    (p + ((2^(i+1) : ℕ) : ℤ))
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((2^(i+1) : ℕ) : ℤ) - (b : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c0 : b = 0
  · have hUM : U = p + ((2^(i+1) : ℕ) : ℤ) := by omega
    rw [← hUM]
    have h1 : x U (2^(j+3) - E - 1) = true := by
      rwa [show b + (2^(j+3) - E - 1) = 2^(j+3) - E - 1 by omega] at hu2
    refine ⟨h1, ?_⟩
    exact (hparA U (E - 1) (by omega)).1 (by omega)
      (by rwa [show E - 1 + 2^(j+3) - 2^(i+1) = 2^(j+3) - E - 1 by omega])
  exfalso
  by_cases c1 : b = E
  · have u := (hparA U b (by omega)).2 (by omega) hu1
    have := rt1h_own (j+3) x hexact (i+1) (by omega) U W b (b + 2^(j+3) - 2^(i+1))
      b0 (b0 + 2^(j+3) - 2^(i+1))
      (by omega) hb0 rfl rfl (by rw [hWv]; omega) hu1 u hW1 hW2
    exact hWne (by rw [← this]; omega)
  by_cases c2 : 2*b ≤ E
  · -- the high offset of the coverer has a rank-i parent; the class at p+E owns that pair
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hE
      omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    have hF : E = 2*2^k := by rw [hE]; ring
    have hF0 : 0 < 2^k := by positivity
    have u := (hpar k (by omega) U (b - 1) (by omega)).1 (by omega)
      (by rwa [show b - 1 + 2^(j+3) - 2^(k+1) = b + (2^(j+3) - E - 1) by omega])
    have hPD := (hpar k (by omega) (p + ((E : ℕ) : ℤ)) (E - 1) (by omega)).2 (by omega) hNi
    have := rt1h_own (j+3) x hexact (k+1) (by omega) U (p + ((E : ℕ) : ℤ))
      (b - 1) (b + (2^(j+3) - E - 1)) (E - 1) (E - 1 + 2^(j+3) - 2^(k+1))
      (by omega) (by omega) (by omega) rfl (by omega) u hu2 hNi hPD
    omega
  · -- the coverer is rooted at p+E+c with 1 ≤ c < E/2; its high offset D-1-c has a rank-(k+1)
    -- parent, and the class at p+E owns that pair through the corner 2^(k+1)-1
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = E - b := ⟨_, rfl⟩
    have hc1 : 1 ≤ c := by omega
    obtain ⟨k, hk1, hk2⟩ : ∃ k, 2^k ≤ c ∧ c < 2^(k+1) :=
      ⟨Nat.log 2 c, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) c⟩
    have hK : (2:ℕ)^(k+1) = 2*2^k := by ring
    have hki : k + 1 < i := by
      refine (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ?_
      omega
    have hk0 : 0 < 2^k := by positivity
    have hle : 2^(k+1) ≤ 2^(i+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hNk := hN (k+1) (by omega)
    rw [← hE] at hNk
    have u := (hpar k (by omega) U (2^(k+1) - 1 - c) (by omega)).1 (by omega)
      (by rwa [show 2^(k+1) - 1 - c + 2^(j+3) - 2^(k+1) = b + (2^(j+3) - E - 1) by omega])
    have hPD := (hpar k (by omega) (p + ((E : ℕ) : ℤ)) (2^(k+1) - 1) (by omega)).2 (by omega) hNk
    have := rt1h_own (j+3) x hexact (k+1) (by omega) U (p + ((E : ℕ) : ℤ))
      (2^(k+1) - 1 - c) (b + (2^(j+3) - E - 1)) (2^(k+1) - 1) (2^(k+1) - 1 + 2^(j+3) - 2^(k+1))
      (by omega) (by omega) (by omega) rfl (by omega) u hu2 hNk hPD
    omega
