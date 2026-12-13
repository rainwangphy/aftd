import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_corners_imp_initial_segment

Topic: combinatorics   Node: aa60cce32a63

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-13); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight m of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let L < m and suppose the class rooted at q contains its corners 2^i - 1 for 1 <= i <= L. Then it contains every offset a < 2^L. (No full class is assumed.)
-/

theorem cycle_power_dyadic_corners_imp_initial_segment (m : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (q : ℤ) (L : ℕ) (hL : L < m)
    (hN : ∀ i, 1 ≤ i → i ≤ L → x q (2^i - 1) = true) :
    ∀ a < 2^L, x q a = true := by
  intro a ha
  have hends : ∀ u : ℤ, x u 0 = true ∧ x u (2^m - 1) = true := by
    intro u
    have h := hexact 0 (by omega) u
    simp at h
    exact h
  have hLm : 2 * 2^L ≤ 2^m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show L + 1 ≤ m by omega)
    rwa [pow_succ, Nat.mul_comm] at this
  have hL0 : 0 < 2^L := by positivity
  by_cases ha0 : a = 0
  · rw [ha0]; exact (hends q).1
  obtain ⟨a', ha', hu1, hu2⟩ := hcover (2^m - 1 - a) (by omega) (by omega) (q + (a : ℤ))
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = q + (a : ℤ) - (a' : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases hs : a' = a
  · have : U = q := by omega
    rw [this, hs] at hu1
    exact hu1
  exfalso
  obtain ⟨s, hsd⟩ : ∃ s : ℕ, s = a - a' := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hsL : s < 2^L := by omega
  obtain ⟨k, hkd⟩ : ∃ k : ℕ, k = Nat.log 2 s := ⟨_, rfl⟩
  have hk1 : 2^k ≤ s := by rw [hkd]; exact Nat.pow_log_le_self 2 (by omega)
  have hk2 : s < 2^(k+1) := by rw [hkd]; exact Nat.lt_pow_succ_log_self (by norm_num) s
  have hkL : k < L := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hk1 hsL)
  have hPL : 2^(k+1) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hI : (2:ℕ)^(k+1) = 2*2^k := by ring
  have hpar := cycle_power_dyadic_tight_class_parent m (k+1) (by omega) (by omega) (x U) (htight U)
    (2^(k+1) - 1 - s) (by omega)
  simp only [Nat.add_sub_cancel] at hpar
  have hlow := hpar.1 (by omega)
    (by rwa [show 2^(k+1) - 1 - s + 2^m - 2^(k+1) = a' + (2^m - 1 - a) by omega])
  have hq := hN (k+1) (by omega) (by omega)
  have := rt1h_own m x hexact (k+1) (by omega) U q (2^(k+1) - 1 - s) (a' + (2^m - 1 - a))
    (2^(k+1) - 1) (2^m - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) hlow hu2 hq (hends q).2
  omega
