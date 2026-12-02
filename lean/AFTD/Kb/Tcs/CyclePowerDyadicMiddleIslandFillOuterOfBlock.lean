import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicOuterBlocksCanonicalBetween
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cycle_power_dyadic_middle_island_fill_outer_of_block

Topic: combinatorics   Node: a964702fbea5

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Outer half of cycle_power_dyadic_middle_island_fill_of_block. Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then every root r with |r - p| ≤ 7g whose offset r - p has 2-adic valuation v < j has canonical outer g-blocks: for a < g, x r a = decide (a < 2^v) and x r (D - 1 - a) = decide (a < 2^v). No island hypothesis is needed.
-/

theorem cycle_power_dyadic_middle_island_fill_outer_of_block (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ v < j, ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^(v+1) = 2^v →
      ∀ a < 2^j, x r a = decide (a < 2^v) ∧ x r (2^(j+3) - 1 - a) = decide (a < 2^v) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by rw [pow_add]; norm_num; ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hfull : ∀ q : ℤ, -7 ≤ q → q ≤ 7 → ∀ a < 2^j,
      x (p + 2^j * q) a = true ∧ x (p + 2^j * q) (2^(j+2+1) - 1 - a) = true := by
    intro q hq1 hq2 a ha
    have hb := hblock (p + 2^j * q) (by nlinarith) (by nlinarith)
      (by rw [show p + 2^j * q - p = 2^j * q by ring]; exact Int.mul_emod_right _ _)
    constructor
    · rw [hb a (by omega), Nat.div_eq_of_lt ha, mul_zero]; exact (hend _).1
    · rw [show 2^(j+2+1) = 2^(j+3) from rfl]
      have e1 : (2^(j+3) - 1 - a) / 2^j = 7 :=
        Nat.div_eq_of_lt_le (by rw [hD]; omega) (by rw [hD]; omega)
      have e2 : (2^(j+3) - 1) / 2^j = 7 :=
        Nat.div_eq_of_lt_le (by rw [hD]; omega) (by rw [hD]; omega)
      rw [hb _ (by omega), e1, ← e2, ← hb _ (by omega)]
      exact (hend _).2
  intro v hv r hr1 hr2 hmod a ha
  have hvle : 2^(v+1) ∣ 2^j := Nat.pow_dvd_pow 2 (by omega)
  have hvlez : (2:ℤ)^(v+1) ∣ 2^j := by exact_mod_cast hvle
  set t := r - p with ht
  set q := t / 2^j with hq
  set s := t % 2^j with hs
  have hts : t = 2^j * q + s := (Int.mul_ediv_add_emod t (2^j)).symm
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by positivity)
  have hs1 : s < 2^j := Int.emod_lt_of_pos _ hgz
  have hmods : s % 2^(v+1) = 2^v := by
    obtain ⟨c0, hc⟩ := hvlez
    have ee : t = s + 2^(v+1) * (c0 * q) := by rw [hts, hc]; ring
    rw [ee, Int.add_mul_emod_self_left] at hmod; exact hmod
  have hsne : s ≠ 0 := by
    intro h0; rw [h0, Int.zero_emod] at hmods
    have : (0:ℤ) < 2^v := by positivity
    omega
  have hq1 : -7 ≤ q := by
    by_contra h; push Not at h
    have h' : q + 1 ≤ -7 := by omega
    have : (2:ℤ)^j * (q + 1) ≤ 2^j * (-7) := mul_le_mul_of_nonneg_left h' hgz.le
    have : -7 * (2:ℤ)^j ≤ t := by rw [ht]; linarith
    nlinarith
  have hq2 : q ≤ 6 := by
    by_contra h; push Not at h
    have h' : 7 ≤ q := by omega
    have : (2:ℤ)^j * 7 ≤ 2^j * q := mul_le_mul_of_nonneg_left h' hgz.le
    have : t ≤ 7 * (2:ℤ)^j := by rw [ht]; linarith
    have : (0:ℤ) < s := lt_of_le_of_ne hs0 (Ne.symm hsne)
    nlinarith
  obtain ⟨q0, s', hq0a, hq0b, hs'0, hs'1, hr, hs'mod⟩ : ∃ q0 : ℤ, ∃ s' : ℕ, -7 ≤ q0 ∧ q0 ≤ 5 ∧ 0 < s' ∧
      s' < 2^(j+1) ∧ r = p + 2^j * q0 + s' ∧ s' % 2^(v+1) = 2^v := by
    obtain ⟨c0, hc⟩ := hvlez
    by_cases hq5 : q ≤ 5
    · refine ⟨q, s.toNat, hq1, hq5, by omega, ?_, ?_, ?_⟩
      · have : s.toNat < 2^j := by
          have : (s.toNat : ℤ) < 2^j := by rw [Int.toNat_of_nonneg hs0]; exact hs1
          exact_mod_cast this
        rw [pow_succ]; omega
      · rw [Int.toNat_of_nonneg hs0]; linarith
      · have : ((s.toNat : ℕ) : ℤ) % 2^(v+1) = 2^v := by rw [Int.toNat_of_nonneg hs0]; exact hmods
        exact_mod_cast this
    · have hq6 : q = 6 := by omega
      refine ⟨5, (s + 2^j).toNat, by norm_num, le_refl _, by omega, ?_, ?_, ?_⟩
      · have : ((s + 2^j).toNat : ℤ) < 2^(j+1) := by
          rw [Int.toNat_of_nonneg (by linarith), pow_succ]; linarith
        exact_mod_cast this
      · rw [Int.toNat_of_nonneg (by linarith)]; rw [ht] at hts; rw [hq6] at hts; linarith
      · have : (((s + 2^j).toNat : ℕ) : ℤ) % 2^(v+1) = 2^v := by
          rw [Int.toNat_of_nonneg (by linarith), hc, show s + 2^(v+1) * c0 = s + 2^(v+1) * c0 from rfl,
            Int.add_mul_emod_self_left]; exact hmods
        exact_mod_cast this
  have h0 := hfull q0 hq0a (by omega)
  have h1 : ∀ a < 2^j, x (p + 2^j * q0 + 2^(j+1)) a = true ∧
      x (p + 2^j * q0 + 2^(j+1)) (2^(j+2+1) - 1 - a) = true := by
    have := hfull (q0 + 2) (by omega) (by omega)
    rwa [show p + 2^j * (q0 + 2) = p + 2^j * q0 + 2^(j+1) by ring] at this
  have L := cycle_power_dyadic_outer_blocks_canonical_between (j+2) j (by omega) x htight hexact hcover
    (p + 2^j * q0) h0 h1 v hv.le s' hs'0 hs'1 hs'mod a ha
  rw [hr]
  exact L
