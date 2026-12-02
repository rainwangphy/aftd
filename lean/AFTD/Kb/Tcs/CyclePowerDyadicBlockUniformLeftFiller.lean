import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandFillOuterOfBlock
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformNoExtremeFiller
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_block_uniform_left_filler

Topic: combinatorics   Node: bbcee8af20f7

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then for every integer t with -6 ≤ t ≤ 7 and every 0 < a < g, the class rooted at p + g·t - a does not contain offset a, and if it contains offset 7g + a then a = g - 2^w for some w < j.
-/

theorem rt1e_room (w a N : ℕ) (hmod : a % 2^(w+1) = 2^w) (hd : 2^(w+1) ∣ N) (haN : a < N) :
    a + 2^w ≤ N := by
  obtain ⟨G, rfl⟩ := hd
  have h := Nat.div_add_mod a (2^(w+1))
  rw [hmod] at h
  set k := a / 2^(w+1) with hk
  have e : (2:ℕ)^(w+1) = 2 * 2^w := by ring
  have hkG : k < G := by
    by_contra hc
    have := Nat.mul_le_mul_left (2^(w+1)) (not_lt.mp hc)
    omega
  have h1 := Nat.mul_le_mul_left (2^(w+1)) (show k + 1 ≤ G from hkG)
  have h2 : 2^(w+1) * (k+1) = 2^(w+1) * k + 2^(w+1) := by ring
  omega

theorem rt1e_owner (D R : ℕ) (x : ℤ → ℕ → Bool) (v : ℤ)
    (h : (Finset.range R).sum (fun a => (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+D-R)).toNat) = 1) :
    ∃ a < R, x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+D-R) = true := by
  by_contra hne
  push Not at hne
  have : (Finset.range R).sum (fun a => (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+D-R)).toNat) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have := hne a (Finset.mem_range.mp ha)
    cases h1 : x (v-(a : ℤ)) a <;> cases h2 : x (v-(a : ℤ)) (a+D-R) <;> simp_all
  omega

theorem cycle_power_dyadic_block_uniform_left_filler (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ t : ℤ, -6 ≤ t → t ≤ 7 → ∀ a : ℕ, 0 < a → a < 2^j →
      x (p + 2^j * t - (a:ℤ)) a = false ∧
      (x (p + 2^j * t - (a:ℤ)) (7 * 2^j + a) = true → ∃ w < j, a = 2^j - 2^w) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgz : (0:ℤ) < 2^j := by positivity
  have houter := cycle_power_dyadic_middle_island_fill_outer_of_block j hj x htight hexact hcover p hblock
  intro t ht1 ht2 a ha0 hag
  obtain ⟨w, hw, hmodw⟩ := rt1e_val_exists j a (by rw [Nat.mod_eq_of_lt hag]; omega)
  have haz : (a:ℤ) < 2^j := by exact_mod_cast hag
  have h1 : (2:ℤ)^j * (-6) ≤ 2^j * t := mul_le_mul_of_nonneg_left ht1 hgz.le
  have h2 : (2:ℤ)^j * t ≤ 2^j * 7 := mul_le_mul_of_nonneg_left ht2 hgz.le
  have hout := houter w hw (p + 2^j * t - (a:ℤ)) (by linarith) (by linarith)
    (by rw [show p + 2^j * t - (a:ℤ) - p = 2^j * t - a by ring]; exact rt1e_mod w j hw a hmodw t)
  constructor
  · rw [(hout a hag).1]
    have := Nat.mod_le a (2^(w+1))
    simp only [decide_eq_false_iff_not]; omega
  · intro hx
    have h := (hout (2^j - 1 - a) (by omega)).2
    rw [show 2^(j+3) - 1 - (2^j - 1 - a) = 7 * 2^j + a by omega, hx] at h
    have hle : 2^j - 1 - a < 2^w := by simpa using h.symm
    exact ⟨w, hw, rt1e_top w a (2^j) hmodw (Nat.pow_dvd_pow 2 (by omega)) hag (by omega)⟩
