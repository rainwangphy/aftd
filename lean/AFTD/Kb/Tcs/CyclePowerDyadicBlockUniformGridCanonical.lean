import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandFillOuterOfBlock
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformGridVertex
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_block_uniform_grid_canonical

Topic: combinatorics   Node: 0fbc426b26c5

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then for every w < j, every integer c ≤ 7 and every offset a < D such that the root r = p + g·c - a lies within 7g of p and r - p has 2-adic valuation w (that is, (r - p) mod 2^(w+1) = 2^w), the class of r has the canonical value at the offset a: x r a = (a < 2^w or D - 2^w ≤ a). No island hypothesis is needed.
-/

theorem cycle_power_dyadic_block_uniform_grid_canonical (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (hblock : ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))) :
    ∀ w < j, ∀ (c : ℤ) (a : ℕ), c ≤ 7 → a < 2^(j+3) →
      p - 7*2^j ≤ p + 2^j * c - (a:ℤ) → p + 2^j * c - (a:ℤ) ≤ p + 7*2^j →
      (p + 2^j * c - (a:ℤ) - p) % 2^(w+1) = 2^w →
      x (p + 2^j * c - (a:ℤ)) a = (decide (a < 2^w) || decide (2^(j+3) - 2^w ≤ a)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  have houter := cycle_power_dyadic_middle_island_fill_outer_of_block j hj x htight hexact hcover p hblock
  have hGM := cycle_power_dyadic_block_uniform_grid_vertex j hj x htight hexact hcover p hblock
  intro w hw c a hc7 haD h1 h2 hmod
  have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
  have hwpos : 0 < 2^w := by positivity
  have hdm := Nat.div_add_mod a (2^j)
  obtain ⟨k, hk⟩ : ∃ k, k = a / 2^j := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u, u = a % 2^j := ⟨_, rfl⟩
  rw [← hk, ← hu'] at hdm
  have hu : u < 2^j := by rw [hu']; exact Nat.mod_lt _ hgpos
  have hk8 : k < 8 := by rw [hk]; exact Nat.div_lt_of_lt_mul (by omega)
  have haz : (a:ℤ) = 2^j * (k:ℤ) + (u:ℤ) := by exact_mod_cast hdm.symm
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · exfalso
      have hdvd : (2:ℤ)^(w+1) ∣ (p + 2^j * c - (a:ℤ) - p) := by
        have h2j : (2:ℤ)^(w+1) ∣ 2^j := by
          exact_mod_cast (Nat.pow_dvd_pow 2 (by omega) : 2^(w+1) ∣ 2^j)
        rw [show p + 2^j * c - (a:ℤ) - p = 2^j * (c - (k:ℤ)) by rw [haz, h0]; push_cast; ring]
        exact Dvd.dvd.mul_right h2j _
      rw [Int.emod_eq_zero_of_dvd hdvd] at hmod
      have : (0:ℤ) < 2^w := by positivity
      omega
    · exact h0
  have hout := houter w hw _ h1 h2 hmod
  have hkk : 2^j * k ≤ 2^j * 7 := Nat.mul_le_mul_left _ (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    rw [(hout a (by omega)).1]
    have hB : ¬ (2^(j+3) - 2^w ≤ a) := by omega
    rw [decide_eq_false hB, Bool.or_false]
  by_cases hk7 : k = 7
  · subst hk7
    have := (hout (2^(j+3) - 1 - a) (by omega)).2
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - a) = a by omega] at this
    rw [this]
    have hA : ¬ (a < 2^w) := by omega
    rw [decide_eq_false hA, Bool.false_or]
    by_cases hc : 2^(j+3) - 2^w ≤ a
    · rw [decide_eq_true hc, decide_eq_true (by omega : 2^(j+3) - 1 - a < 2^w)]
    · rw [decide_eq_false hc, decide_eq_false (by omega : ¬ (2^(j+3) - 1 - a < 2^w))]
  · have hk1 : 2^j * 1 ≤ 2^j * k := Nat.mul_le_mul_left _ (by omega)
    have hk6 : 2^j * k ≤ 2^j * 6 := Nat.mul_le_mul_left _ (by omega)
    have htk : -6 ≤ c - (k:ℤ) := by
      by_contra h
      have h' : c - (k:ℤ) ≤ -7 := by omega
      have h3 : (2:ℤ)^j * (c - (k:ℤ)) ≤ 2^j * (-7) := mul_le_mul_of_nonneg_left h' hgz.le
      have h4 : (0:ℤ) < (u:ℤ) := by exact_mod_cast hu0
      nlinarith
    have := hGM c hc7 k (by omega) htk u hu0 hu
    rw [hdm] at this
    rw [this]
    have hA : ¬ (a < 2^w) := by omega
    have hB : ¬ (2^(j+3) - 2^w ≤ a) := by omega
    rw [decide_eq_false hA, decide_eq_false hB]; rfl
