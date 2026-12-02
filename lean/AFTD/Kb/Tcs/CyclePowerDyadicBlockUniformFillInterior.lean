import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandFillOuterOfBlock
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformNoExtremeFiller
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformLeftFiller
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformGridOwner
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_block_uniform_fill_interior

Topic: combinatorics   Node: 1813e5dc4f6c

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then every root r with p - 3g < r < p + 4g whose offset r - p has 2-adic valuation v < j (that is, (r - p) mod 2^(v+1) = 2^v) carries exactly [0, 2^v) ∪ [D - 2^v, D): x r a = (a < 2^v or D - 2^v ≤ a) for every a < D. No island hypothesis is needed.
-/

theorem cycle_power_dyadic_block_uniform_fill_interior (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ v < j, ∀ r : ℤ, p - 3*2^j < r → r < p + 4*2^j → (r - p) % 2^(v+1) = 2^v →
      ∀ a < 2^(j+3), x r a = (decide (a < 2^v) || decide (2^(j+3) - 2^v ≤ a)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  obtain ⟨hG1, hG2⟩ := cycle_power_dyadic_block_uniform_grid_owner j hj x htight hexact hcover p hblock
  have houter := cycle_power_dyadic_middle_island_fill_outer_of_block j hj x htight hexact hcover p hblock
  have hpar1 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  have hpar2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hpar1
  simp only [show j + 2 - 1 = j + 1 from rfl] at hpar2
  have huniq1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniq2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  intro v hv r hr1 hr2 hmod
  have hvlt : 2^v < 2^j := Nat.pow_lt_pow_right (by norm_num) hv
  have hvpos : 0 < 2^v := by positivity
  have hvlez : (2:ℤ)^(v+1) ∣ 2^j := by
    exact_mod_cast (Nat.pow_dvd_pow 2 (by omega) : 2^(v+1) ∣ 2^j)
  -- r - p = g f + ρ
  have hts : r - p = 2^j * ((r - p) / 2^j) + (r - p) % 2^j := (Int.mul_ediv_add_emod (r - p) (2^j)).symm
  have hs0 : 0 ≤ (r - p) % 2^j := Int.emod_nonneg _ (by positivity)
  have hs1 : (r - p) % 2^j < 2^j := Int.emod_lt_of_pos _ hgz
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = (r - p) / 2^j := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ := Int.eq_ofNat_of_zero_le hs0
  rw [← hf, hρ] at hts
  rw [hρ] at hs1
  have hmods : (ρ:ℤ) % 2^(v+1) = 2^v := by
    obtain ⟨c, hc⟩ := hvlez
    have e : r - p = (ρ:ℤ) + 2^(v+1) * (c * f) := by rw [hts, hc]; ring
    rw [e, Int.add_mul_emod_self_left] at hmod; exact hmod
  have hρlt : ρ < 2^j := by exact_mod_cast hs1
  have hρmod : ρ % 2^(v+1) = 2^v := by exact_mod_cast hmods
  have hρge : 2^v ≤ ρ := by have := Nat.mod_le ρ (2^(v+1)); omega
  have hroom := rt1e_room v ρ (2^j) hρmod (Nat.pow_dvd_pow 2 (by omega)) hρlt
  have hr : r = p + 2^j * f + (ρ:ℤ) := by linarith
  have hf1 : -3 ≤ f := by
    by_contra h
    have h' : f ≤ -4 := by omega
    have : (2:ℤ)^j * f ≤ 2^j * (-4) := mul_le_mul_of_nonneg_left h' hgz.le
    linarith
  have hf2 : f ≤ 3 := by
    by_contra h
    have h' : 4 ≤ f := by omega
    have : (2:ℤ)^j * 4 ≤ 2^j * f := mul_le_mul_of_nonneg_left h' hgz.le
    have : (0:ℤ) ≤ ρ := by positivity
    linarith
  have hout := houter v hv r (by linarith) (by linarith) hmod
  -- T1
  have hT1 : ∀ a' < 2^j, x r (a' + 6 * 2^j) = false := by
    intro a' ha'
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hlowa := ((hpar1 r) a' (by omega)).1 (by omega)
      (by rw [show a' + 2^(j+3) - 2^(j+1) = a' + 6 * 2^j by omega]; exact hx)
    have hav : a' < 2^v := by
      have := (hout a' ha').1; rw [hlowa] at this; simpa using this.symm
    obtain ⟨b, hb, hb0, hb1⟩ := hG1 f (by omega) (by omega) (ρ + a') (by omega)
    have hbb : 2^j * b ≤ 2^j * 1 := Nat.mul_le_mul_left _ (by omega)
    have hu1 : r + (a':ℤ) - ((2^j * b + (ρ + a') : ℕ) : ℤ) = p + 2^j * (f - (b:ℤ)) := by
      rw [hr]; push_cast; ring
    have := huniq1 (r + a') (2^j * b + (ρ + a')) a' (by omega) (by omega)
      (by rw [hu1]; exact hb0)
      (by rw [hu1, show 2^j * b + (ρ + a') + 2^(j+3) - 2^(j+1) = 2^j * b + (ρ + a') + 6 * 2^j by omega]; exact hb1)
      (by rw [add_sub_cancel_right]; exact hlowa)
      (by rw [add_sub_cancel_right, show a' + 2^(j+3) - 2^(j+1) = a' + 6 * 2^j by omega]; exact hx)
    omega
  -- T2
  have hT2 : ∀ h < 2^j, x r (2 * 2^j - 1 - h) = false := by
    intro h hh
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨A, hA⟩ : ∃ A, A = 2 * 2^j - 1 - h := ⟨_, rfl⟩
    rw [← hA] at hx
    have hpa := ((hpar1 r) A (by omega)).2 (by omega) hx
    have hhv : h < 2^v := by
      have := (hout h hh).2
      rw [show 2^(j+3) - 1 - h = A + 2^(j+3) - 2^(j+1) by omega, hpa] at this; simpa using this.symm
    obtain ⟨E, hE⟩ : ∃ E, E = ρ - 1 - h := ⟨_, rfl⟩
    obtain ⟨b, hb, hb0, hb1⟩ := hG1 (f+2) (by omega) (by omega) E (by omega)
    have hbb : 2^j * b ≤ 2^j * 1 := Nat.mul_le_mul_left _ (by omega)
    have ea : ρ + A = 2 * 2^j + E := by omega
    have eaz : (ρ:ℤ) + (A:ℤ) = 2 * 2^j + (E:ℤ) := by exact_mod_cast ea
    have hu1 : r + (A:ℤ) - ((2^j * b + E : ℕ) : ℤ) = p + 2^j * (f + 2 - (b:ℤ)) := by
      rw [hr]; push_cast; linear_combination eaz
    have := huniq1 (r + A) (2^j * b + E) A (by omega) (by omega)
      (by rw [hu1]; exact hb0)
      (by rw [hu1, show 2^j * b + E + 2^(j+3) - 2^(j+1) = 2^j * b + E + 6 * 2^j by omega]; exact hb1)
      (by rw [add_sub_cancel_right]; exact hx)
      (by rw [add_sub_cancel_right]; exact hpa)
    omega
  -- T3
  have hT3 : ∀ a' < 2^j, x r (a' + 4 * 2^j) = false := by
    intro a' ha'
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hlowa := ((hpar2 r) a' (by omega)).1 (by omega)
      (by rw [show a' + 2^(j+3) - 2^(j+2) = a' + 4 * 2^j by omega]; exact hx)
    have hav : a' < 2^v := by
      have := (hout a' ha').1; rw [hlowa] at this; simpa using this.symm
    obtain ⟨b, hb, hb0, hb1⟩ := hG2 f (by omega) (by omega) (ρ + a') (by omega)
    have hbb : 2^j * b ≤ 2^j * 3 := Nat.mul_le_mul_left _ (by omega)
    have hu1 : r + (a':ℤ) - ((2^j * b + (ρ + a') : ℕ) : ℤ) = p + 2^j * (f - (b:ℤ)) := by
      rw [hr]; push_cast; ring
    have := huniq2 (r + a') (2^j * b + (ρ + a')) a' (by omega) (by omega)
      (by rw [hu1]; exact hb0)
      (by rw [hu1, show 2^j * b + (ρ + a') + 2^(j+3) - 2^(j+2) = 2^j * b + (ρ + a') + 4 * 2^j by omega]; exact hb1)
      (by rw [add_sub_cancel_right]; exact hlowa)
      (by rw [add_sub_cancel_right, show a' + 2^(j+3) - 2^(j+2) = a' + 4 * 2^j by omega]; exact hx)
    omega
  -- T4
  have hT4 : ∀ h < 2^j, x r (4 * 2^j - 1 - h) = false := by
    intro h hh
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨A, hA⟩ : ∃ A, A = 4 * 2^j - 1 - h := ⟨_, rfl⟩
    rw [← hA] at hx
    have hpa := ((hpar2 r) A (by omega)).2 (by omega) hx
    have hhv : h < 2^v := by
      have := (hout h hh).2
      rw [show 2^(j+3) - 1 - h = A + 2^(j+3) - 2^(j+2) by omega, hpa] at this; simpa using this.symm
    obtain ⟨E, hE⟩ : ∃ E, E = ρ - 1 - h := ⟨_, rfl⟩
    obtain ⟨b, hb, hb0, hb1⟩ := hG2 (f+4) (by omega) (by omega) E (by omega)
    have hbb : 2^j * b ≤ 2^j * 3 := Nat.mul_le_mul_left _ (by omega)
    have ea : ρ + A = 4 * 2^j + E := by omega
    have eaz : (ρ:ℤ) + (A:ℤ) = 4 * 2^j + (E:ℤ) := by exact_mod_cast ea
    have hu1 : r + (A:ℤ) - ((2^j * b + E : ℕ) : ℤ) = p + 2^j * (f + 4 - (b:ℤ)) := by
      rw [hr]; push_cast; linear_combination eaz
    have := huniq2 (r + A) (2^j * b + E) A (by omega) (by omega)
      (by rw [hu1]; exact hb0)
      (by rw [hu1, show 2^j * b + E + 2^(j+3) - 2^(j+2) = 2^j * b + E + 4 * 2^j by omega]; exact hb1)
      (by rw [add_sub_cancel_right]; exact hx)
      (by rw [add_sub_cancel_right]; exact hpa)
    omega
  intro a ha
  by_cases c0 : a < 2^j
  · rw [(hout a c0).1]
    have hB : ¬ (2^(j+3) - 2^v ≤ a) := by omega
    rw [decide_eq_false hB, Bool.or_false]
  by_cases c7 : 7 * 2^j ≤ a
  · have := (hout (2^(j+3) - 1 - a) (by omega)).2
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - a) = a by omega] at this
    rw [this]
    have hA : ¬ (a < 2^v) := by omega
    rw [decide_eq_false hA, Bool.false_or]
    by_cases hc : 2^(j+3) - 2^v ≤ a
    · rw [decide_eq_true hc, decide_eq_true (by omega : 2^(j+3) - 1 - a < 2^v)]
    · rw [decide_eq_false hc, decide_eq_false (by omega : ¬ (2^(j+3) - 1 - a < 2^v))]
  have hA : ¬ (a < 2^v) := by omega
  have hB : ¬ (2^(j+3) - 2^v ≤ a) := by omega
  rw [decide_eq_false hA, decide_eq_false hB]
  show x r a = false
  by_cases c1 : a < 2 * 2^j
  · have := hT2 (2 * 2^j - 1 - a) (by omega)
    rwa [show 2 * 2^j - 1 - (2 * 2^j - 1 - a) = a by omega] at this
  by_cases c2 : a < 3 * 2^j
  · by_contra hx
    rw [Bool.not_eq_false] at hx
    have hp := ((hpar2 r) a (by omega)).2 (by omega) hx
    have := hT1 (a - 2 * 2^j) (by omega)
    rw [show a - 2 * 2^j + 6 * 2^j = a + 2^(j+3) - 2^(j+2) by omega] at this
    rw [this] at hp; exact Bool.false_ne_true hp
  by_cases c3 : a < 4 * 2^j
  · have := hT4 (4 * 2^j - 1 - a) (by omega)
    rwa [show 4 * 2^j - 1 - (4 * 2^j - 1 - a) = a by omega] at this
  by_cases c4 : a < 5 * 2^j
  · have := hT3 (a - 4 * 2^j) (by omega)
    rwa [show a - 4 * 2^j + 4 * 2^j = a by omega] at this
  by_cases c5 : a < 6 * 2^j
  · by_contra hx
    rw [Bool.not_eq_false] at hx
    have hp := ((hpar2 r) (a - 4 * 2^j) (by omega)).1 (by omega)
      (by rw [show a - 4 * 2^j + 2^(j+3) - 2^(j+2) = a by omega]; exact hx)
    have := hT2 (2 * 2^j - 1 - (a - 4 * 2^j)) (by omega)
    rw [show 2 * 2^j - 1 - (2 * 2^j - 1 - (a - 4 * 2^j)) = a - 4 * 2^j by omega] at this
    rw [this] at hp; exact Bool.false_ne_true hp
  · have := hT1 (a - 6 * 2^j) (by omega)
    rwa [show a - 6 * 2^j + 6 * 2^j = a by omega] at this
