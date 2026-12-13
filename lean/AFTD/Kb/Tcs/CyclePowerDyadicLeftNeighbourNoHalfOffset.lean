import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_left_neighbour_no_half_offset

Topic: combinatorics   Node: 0d93195852d9

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-13); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight m of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let l + 3 < m and write E = 2^l. Suppose the class rooted at h contains the offset D - 2E - 1 (hence, by a parent step, 2E - 1), the class rooted at h - 4E contains the offset 2E, and the rank-(l+3) pair whose left vertex is h is owned by a class rooted at W = h - b0 (it contains b0 and b0 + D - 8E, b0 < 8E) with b0 < 4E or b0 >= 6E. Then the class rooted at h - E does not contain the offset E (the vertex h). (No full class is assumed.)
-/

theorem cycle_power_dyadic_left_neighbour_no_half_offset (m l : ℕ) (hl : l + 3 < m)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h : ℤ) (hb : x h (2^m - 2^(l+1) - 1) = true)
    (hc : x (h - ((2^(l+2) : ℕ) : ℤ)) (2^(l+1)) = true)
    (W : ℤ) (b0 : ℕ) (hb0 : b0 < 2^(l+3)) (hWv : W + (b0 : ℤ) = h)
    (hW1 : x W b0 = true) (hW2 : x W (b0 + 2^m - 2^(l+3)) = true)
    (hWr : b0 < 2^(l+2) ∨ 6 * 2^l ≤ b0) :
    x (h - ((2^l : ℕ) : ℤ)) (2^l) = false := by
  by_contra hne
  have hY : x (h - ((2^l : ℕ) : ℤ)) (2^l) = true := by
    cases hh : x (h - ((2^l : ℕ) : ℤ)) (2^l)
    · exact absurd hh hne
    · rfl
  have e1 : (2:ℕ)^(l+1) = 2*2^l := by ring
  have e2 : (2:ℕ)^(l+2) = 4*2^l := by ring
  have e3 : (2:ℕ)^(l+3) = 8*2^l := by ring
  have hE0 : 0 < 2^l := by positivity
  have hDm : 16 * 2^l ≤ 2^m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show l + 4 ≤ m by omega)
    rw [show (2:ℕ)^(l+4) = 16*2^l by ring] at this
    exact this
  have hzero : ∀ u : ℤ, x u 0 = true := by
    intro u
    have hh := hexact 0 (by omega) u
    simp at hh
    exact hh.1
  have hp1 : ∀ (q : ℤ) (b : ℕ), b < 2^(l+1) →
      (b < 2^l → x q (b + 2^m - 2^(l+1)) = true → x q b = true) ∧
      (2^l ≤ b → x q b = true → x q (b + 2^m - 2^(l+1)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (l+1) (by omega) (by omega) (x q) (htight q) b hh
  have hp2 : ∀ (q : ℤ) (b : ℕ), b < 2^(l+2) →
      (b < 2^(l+1) → x q (b + 2^m - 2^(l+2)) = true → x q b = true) ∧
      (2^(l+1) ≤ b → x q b = true → x q (b + 2^m - 2^(l+2)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (l+2) (by omega) (by omega) (x q) (htight q) b hh
  have hp3 : ∀ (q : ℤ) (b : ℕ), b < 2^(l+3) →
      (b < 2^(l+2) → x q (b + 2^m - 2^(l+3)) = true → x q b = true) ∧
      (2^(l+2) ≤ b → x q b = true → x q (b + 2^m - 2^(l+3)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (l+3) (by omega) (by omega) (x q) (htight q) b hh
  have hown1 := rt1h_own m x hexact (l+1) (by omega)
  have hown2 := rt1h_own m x hexact (l+2) (by omega)
  have hown3 := rt1h_own m x hexact (l+3) (by omega)
  have hcov := hcover
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^l := ⟨_, rfl⟩
  obtain ⟨Dm, hDd⟩ : ∃ Dm : ℕ, Dm = 2^m := ⟨_, rfl⟩
  rw [← hE] at e1 e2 e3 hE0 hDm hY hWr
  rw [e1] at hp1 hown1 hb
  rw [e1, e2] at hp2
  rw [e2] at hown2 hWr
  rw [e2, e3] at hp3
  rw [e3] at hown3 hb0 hW2
  rw [e2, e1] at hc
  rw [← hE] at hp1
  rw [← hDd] at hp1 hp2 hp3 hown1 hown2 hown3 hDm hb hW2 hcov
  obtain ⟨Y, hYd⟩ : ∃ Y : ℤ, Y = h - (E : ℤ) := ⟨_, rfl⟩
  rw [← hYd] at hY
  obtain ⟨C0, hCd⟩ : ∃ C0 : ℤ, C0 = h - ((4*E : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hCd] at hc
  have hY2 : x Y (E + Dm - 2*E) = true := (hp1 Y E (by omega)).2 le_rfl hY
  have hb1 : x h (2*E - 1) = true := (hp2 h (2*E - 1) (by omega)).1 (by omega)
    (by rwa [show 2*E - 1 + Dm - 4*E = Dm - 2*E - 1 by omega])
  have hc2 : x C0 (2*E + Dm - 4*E) = true := (hp2 C0 (2*E) (by omega)).2 le_rfl hc
  -- Step 1: the pair (h, h + D - 6E) is covered by Y, which then contains 3E and D - E
  have step1 : x Y (3*E) = true ∧ x Y (3*E + Dm - 4*E) = true := by
    obtain ⟨a, ha, hu1, hu2⟩ := hcov (Dm - 6*E) (by omega) (by omega) h
    obtain ⟨V, hV⟩ : ∃ V : ℤ, V = h - (a : ℤ) := ⟨_, rfl⟩
    rw [← hV] at hu1 hu2
    by_cases c1 : 4*E ≤ a
    · exfalso
      have u := (hp3 V a (by omega)).2 c1 hu1
      have := hown3 V W a (a + Dm - 8*E) b0 (b0 + Dm - 8*E)
        (by omega) hb0 rfl rfl (by omega) hu1 u hW1 hW2
      omega
    by_cases c2 : 2*E ≤ a
    · exfalso
      have u := (hp2 V (a - 2*E) (by omega)).1 (by omega)
        (by rwa [show a - 2*E + Dm - 4*E = a + (Dm - 6*E) by omega])
      have := hown2 V C0 (a - 2*E) (a + (Dm - 6*E)) (2*E) (2*E + Dm - 4*E)
        (by omega) (by omega) (by omega) rfl (by omega) u hu2 hc hc2
      omega
    · have u3 := (hp3 V (a + 2*E) (by omega)).1 (by omega)
        (by rwa [show a + 2*E + Dm - 8*E = a + (Dm - 6*E) by omega])
      have u2 := (hp2 V (a + 2*E) (by omega)).2 (by omega) u3
      have hVY := hown1 V Y a (a + 2*E + Dm - 4*E) E (E + Dm - 2*E)
        (by omega) (by omega) (by omega) rfl (by omega) hu1 u2 hY hY2
      have haE : a = E := by omega
      rw [hVY, haE] at u3 u2
      exact ⟨by rwa [show E + 2*E = 3*E by omega] at u3,
        by rwa [show E + 2*E = 3*E by omega] at u2⟩
  obtain ⟨hY3, hY4⟩ := step1
  -- Step 2: the pair (h + 2E - 1, h + D - 2E) is covered by the class at h, which then owns
  -- the rank-(l+1) pair at h that Y owns
  obtain ⟨a, ha, hu1, hu2⟩ := hcov (Dm - 4*E + 1) (by omega) (by omega) (h + ((2*E : ℕ) : ℤ) - 1)
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = h + ((2*E : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c1 : 2*E ≤ a
  · have u := (hp2 U a (by omega)).2 c1 hu1
    have := hown2 U h a (a + Dm - 4*E) (2*E - 1) (Dm - 2*E - 1)
      (by omega) (by omega) rfl (by omega) (by omega) hu1 u hb1 hb
    omega
  by_cases c2 : a + 1 < 2*E
  · have u := (hp2 U (a + 1) (by omega)).1 (by omega)
      (by rwa [show a + 1 + Dm - 4*E = a + (Dm - 4*E + 1) by omega])
    have := hown2 U Y (a + 1) (a + (Dm - 4*E + 1)) (3*E) (3*E + Dm - 4*E)
      (by omega) (by omega) (by omega) rfl (by omega) u hu2 hY3 hY4
    omega
  · have hUh : U = h := by omega
    rw [hUh, show a + (Dm - 4*E + 1) = Dm - 2*E by omega] at hu2
    have := hown1 h Y 0 (Dm - 2*E) E (E + Dm - 2*E)
      (by omega) (by omega) (by omega) rfl (by omega) (hzero h) hu2 hY hY2
    omega
