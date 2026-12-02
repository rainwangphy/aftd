import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandFillOuterOfBlock
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_block_uniform_no_extreme_filler

Topic: combinatorics   Node: 61d7aaec2d21

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then for every integer c with -8 ≤ c ≤ 5 and every v < j the class rooted at p + g·c + 2^v does not contain offset 2g - 2^v, and for every integer c with -9 ≤ c ≤ 3 and every v < j the class rooted at p + g·c + 2^v does not contain offset 4g - 2^v. No island hypothesis is needed.
-/

theorem rt1e_val_exists (j : ℕ) : ∀ a : ℕ, a % 2^j ≠ 0 → ∃ w < j, a % 2^(w+1) = 2^w := by
  induction j with
  | zero => intro a h; simp [Nat.mod_one] at h
  | succ j ih =>
    intro a h
    by_cases hodd : a % 2 = 1
    · exact ⟨0, by omega, by simpa using hodd⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
      have hb : b % 2^j ≠ 0 := by
        intro hb0
        apply h
        rw [pow_succ, mul_comm (2^j) 2, Nat.mul_mod_mul_left, hb0]
      obtain ⟨w, hw, hmod⟩ := ih b hb
      refine ⟨w+1, by omega, ?_⟩
      rw [show (2:ℕ)^(w+1+1) = 2 * 2^(w+1) by ring, Nat.mul_mod_mul_left, hmod]; ring

theorem rt1e_mod (w j : ℕ) (hw : w < j) (a : ℕ) (ha : a % 2^(w+1) = 2^w) (z : ℤ) :
    ((2:ℤ)^j * z - a) % 2^(w+1) = 2^w := by
  obtain ⟨G, hG⟩ : ∃ G : ℤ, (2:ℤ)^j = 2^(w+1) * G :=
    ⟨2^(j-(w+1)), by rw [← pow_add]; congr 1; omega⟩
  have h := Nat.div_add_mod a (2^(w+1))
  rw [ha] at h
  have ha' : (a:ℤ) = 2^(w+1) * ((a / 2^(w+1) : ℕ) : ℤ) + 2^w := by exact_mod_cast h.symm
  have e : (2:ℤ)^j * z - a = 2^w + 2^(w+1) * (G * z - ((a / 2^(w+1) : ℕ) : ℤ) - 1) := by
    rw [hG]; nth_rewrite 1 [ha']; ring
  rw [e, Int.add_mul_emod_self_left]
  have : (0:ℤ) < 2^w := by positivity
  exact Int.emod_eq_of_lt this.le (by rw [pow_succ]; linarith)

theorem rt1e_top (w a N : ℕ) (hmod : a % 2^(w+1) = 2^w) (hd : 2^(w+1) ∣ N) (haN : a < N)
    (hle : N - a ≤ 2^w) : a = N - 2^w := by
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

theorem cycle_power_dyadic_block_uniform_no_extreme_filler (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ c : ℤ, -8 ≤ c → c ≤ 5 → ∀ v < j, x (p + 2^j * c + 2^v) (2 * 2^j - 2^v) = false) ∧
    (∀ c : ℤ, -9 ≤ c → c ≤ 3 → ∀ v < j, x (p + 2^j * c + 2^v) (4 * 2^j - 2^v) = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  have houter := cycle_power_dyadic_middle_island_fill_outer_of_block j hj x htight hexact hcover p hblock
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hpar1 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  have hpar2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hpar1
  simp only [show j + 2 - 1 = j + 1 from rfl] at hpar2
  have huniq1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniq2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  -- a filler W - a with 0 < a < g does not contain a (W a multiple of g in the window, at least -6g)
  have hlow : ∀ t : ℤ, -6 ≤ t → t ≤ 7 → ∀ a : ℕ, 0 < a → a < 2^j →
      x (p + 2^j * t - (a:ℤ)) a = false := by
    intro t ht1 ht2 a ha0 hag
    obtain ⟨w, hw, hmodw⟩ := rt1e_val_exists j a (by rw [Nat.mod_eq_of_lt hag]; omega)
    have haz : (a:ℤ) < 2^j := by exact_mod_cast hag
    have h1 : (2:ℤ)^j * (-6) ≤ 2^j * t := mul_le_mul_of_nonneg_left ht1 hgz.le
    have h2 : (2:ℤ)^j * t ≤ 2^j * 7 := mul_le_mul_of_nonneg_left ht2 hgz.le
    have := (houter w hw (p + 2^j * t - (a:ℤ)) (by linarith) (by linarith)
      (by rw [show p + 2^j * t - (a:ℤ) - p = 2^j * t - a by ring]; exact rt1e_mod w j hw a hmodw t) a hag).1
    rw [this]
    have := Nat.mod_le a (2^(w+1))
    simp only [decide_eq_false_iff_not]; omega
  -- E2
  have hE2 : ∀ c : ℤ, -8 ≤ c → c ≤ 5 → ∀ v < j, x (p + 2^j * c + 2^v) (2 * 2^j - 2^v) = false := by
    intro c hc1 hc2 v hv
    have hvlt : 2^v < 2^j := Nat.pow_lt_pow_right (by norm_num) hv
    have hvpos : 0 < 2^v := by positivity
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hrW : p + 2^j * c + 2^v = p + 2^j * (c+2) - ((2*2^j - 2^v : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show 2^v ≤ 2*2^j by omega)]; ring
    rw [hrW] at hx
    have hr1 := ((hpar1 _) (2*2^j-2^v) (by omega)).2 (by omega) hx
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (6*2^j + 2^v) (by omega) (by omega) (p + 2^j * (c+2))
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0
      have hW0 : p + 2^j * (c+2) - ((0:ℕ):ℤ) = p + 2^j * (c+2) := by simp
      have h1 : (2:ℤ)^j * (-7) ≤ 2^j * (c+2) := mul_le_mul_of_nonneg_left (by omega) hgz.le
      have h2 : (2:ℤ)^j * (c+2) ≤ 2^j * 7 := mul_le_mul_of_nonneg_left (by omega) hgz.le
      have hb := hblock (p + 2^j * (c+2)) (by linarith) (by linarith)
        (by rw [show p + 2^j * (c+2) - p = 2^j * (c+2) by ring]; exact Int.mul_emod_right _ _)
        (6*2^j+2^v) (by omega)
      rw [Nat.div_eq_of_lt_le (by omega) (by omega : 6*2^j+2^v < (6+1) * 2^j)] at hb
      rw [hW0, Nat.zero_add, hb] at ha1
      have h6 : x (p + 2^j * (c+2) - ((0:ℕ):ℤ)) (0 + 2^(j+3) - 2^(j+1)) = true := by
        rw [hW0, show 0 + 2^(j+3) - 2^(j+1) = 2^j * 6 by omega]; exact ha1
      have := huniq1 _ 0 (2*2^j-2^v) (by omega) (by omega) ha0 h6 hx hr1
      omega
    · by_cases hag : a < 2^j
      · have := hlow (c+2) (by omega) (by omega) a hapos hag
        rw [this] at ha0; exact Bool.false_ne_true ha0
      · have hp := ((hpar1 _) a (by omega)).2 (by omega) ha0
        have := huniq1 _ a (2*2^j-2^v) (by omega) (by omega) ha0 hp hx hr1
        omega
  refine ⟨hE2, ?_⟩
  intro c hc1 hc2 v hv
  have hvlt : 2^v < 2^j := Nat.pow_lt_pow_right (by norm_num) hv
  have hvpos : 0 < 2^v := by positivity
  by_contra hx
  rw [Bool.not_eq_false] at hx
  have hrW : p + 2^j * c + 2^v = p + 2^j * (c+4) - ((4*2^j - 2^v : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (show 2^v ≤ 4*2^j by omega)]; ring
  rw [hrW] at hx
  have hr1 := ((hpar2 _) (4*2^j-2^v) (by omega)).2 (by omega) hx
  obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j + 2^v) (by omega) (by omega) (p + 2^j * (c+4))
  have h1 : (2:ℤ)^j * (-7) ≤ 2^j * (c+4) := mul_le_mul_of_nonneg_left (by omega) hgz.le
  have h2 : (2:ℤ)^j * (c+4) ≤ 2^j * 7 := mul_le_mul_of_nonneg_left (by omega) hgz.le
  have h3 : (2:ℤ)^j * (-6) ≤ 2^j * (c+3) := mul_le_mul_of_nonneg_left (by omega) hgz.le
  by_cases ha2g : 2 * 2^j ≤ a
  · have hp := ((hpar2 _) a (by omega)).2 (by omega) ha0
    have := huniq2 _ a (4*2^j-2^v) (by omega) (by omega) ha0 hp hx hr1
    omega
  rcases Nat.eq_zero_or_pos a with h0 | hapos
  · subst h0
    have hW0 : p + 2^j * (c+4) - ((0:ℕ):ℤ) = p + 2^j * (c+4) := by simp
    have hb := hblock (p + 2^j * (c+4)) (by linarith) (by linarith)
      (by rw [show p + 2^j * (c+4) - p = 2^j * (c+4) by ring]; exact Int.mul_emod_right _ _)
      (4*2^j+2^v) (by omega)
    rw [Nat.div_eq_of_lt_le (by omega) (by omega : 4*2^j+2^v < (4+1) * 2^j)] at hb
    rw [hW0, Nat.zero_add, hb] at ha1
    have h6 : x (p + 2^j * (c+4) - ((0:ℕ):ℤ)) (0 + 2^(j+3) - 2^(j+2)) = true := by
      rw [hW0, show 0 + 2^(j+3) - 2^(j+2) = 2^j * 4 by omega]; exact ha1
    have := huniq2 _ 0 (4*2^j-2^v) (by omega) (by omega) ha0 h6 hx hr1
    omega
  by_cases hag : a < 2^j
  · have := hlow (c+4) (by omega) (by omega) a hapos hag
    rw [this] at ha0; exact Bool.false_ne_true ha0
  by_cases hage : a = 2^j
  · subst hage
    have hWg : p + 2^j * (c+4) - ((2^j:ℕ):ℤ) = p + 2^j * (c+3) := by push_cast; ring
    have hb := hblock (p + 2^j * (c+3)) (by linarith) (by linarith)
      (by rw [show p + 2^j * (c+3) - p = 2^j * (c+3) by ring]; exact Int.mul_emod_right _ _)
      (2^j + (4*2^j+2^v)) (by omega)
    rw [Nat.div_eq_of_lt_le (by omega) (by omega : 2^j + (4*2^j+2^v) < (5+1) * 2^j)] at hb
    have h6 : x (p + 2^j * (c+4) - ((2^j:ℕ):ℤ)) (2^j + 2^(j+3) - 2^(j+2)) = true := by
      rw [show 2^j + 2^(j+3) - 2^(j+2) = 2^j * 5 by omega, hWg, ← hb, ← hWg]; exact ha1
    have := huniq2 _ (2^j) (4*2^j-2^v) (by omega) (by omega) ha0 h6 hx hr1
    omega
  · -- g < a < 2g: an E2 filler at c + 2
    have hp := ((hpar1 _) a (by omega)).2 (by omega) ha0
    obtain ⟨w, hw, hmodw⟩ := rt1e_val_exists j a (by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    have haz : (a:ℤ) < 2 * 2^j := by exact_mod_cast (show a < 2 * 2^j by omega)
    have haz' : (2:ℤ)^j < a := by exact_mod_cast (show 2^j < a by omega)
    have hout := (houter w hw (p + 2^j * (c+4) - (a:ℤ)) (by linarith) (by linarith)
      (by rw [show p + 2^j * (c+4) - (a:ℤ) - p = 2^j * (c+4) - a by ring]; exact rt1e_mod w j hw a hmodw _)
      (2*2^j - 1 - a) (by omega)).2
    rw [show 2^(j+3) - 1 - (2*2^j - 1 - a) = a + 2^(j+3) - 2^(j+1) by omega, hp] at hout
    have hle : 2*2^j - 1 - a < 2^w := by simpa using hout.symm
    have hdvd : 2^(w+1) ∣ 2 * 2^j := Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) 2
    have haeq := rt1e_top w a (2*2^j) hmodw hdvd (by omega) (by omega)
    have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
    have := hE2 (c+2) (by omega) (by omega) w hw
    rw [show p + 2^j * (c+2) + 2^w = p + 2^j * (c+4) - (a:ℤ) by
      rw [haeq]; push_cast [Nat.cast_sub (show 2^w ≤ 2*2^j by omega)]; ring, ← haeq] at this
    rw [this] at ha0; exact Bool.false_ne_true ha0
