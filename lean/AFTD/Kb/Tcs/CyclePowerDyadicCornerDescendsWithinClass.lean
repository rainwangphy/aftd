import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_corner_descends_within_class

Topic: combinatorics   Node: 0cc6fb6f59ae

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-13); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight m of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let l + 2 < m and write E = 2^l. Suppose the class rooted at h contains the offset D - 2E - 1 (hence 2E - 1), the class rooted at h - 2E contains the offsets 2E - 1 and D - E - 1 (hence E - 1), and the rank-(l+2) pair whose left vertex is h is owned by a class rooted at W = h - b0 (it contains b0 and b0 + D - 4E, b0 < 4E) with b0 < 2E or b0 > 3E. Then the class rooted at h contains the offset E - 1. (No full class is assumed.)
-/

theorem cycle_power_dyadic_corner_descends_within_class (m l : ℕ) (hl : l + 2 < m)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h : ℤ) (hb : x h (2^m - 2^(l+1) - 1) = true)
    (hS1 : x (h - ((2^(l+1) : ℕ) : ℤ)) (2^(l+1) - 1) = true)
    (hS2 : x (h - ((2^(l+1) : ℕ) : ℤ)) (2^m - 2^l - 1) = true)
    (W : ℤ) (b0 : ℕ) (hb0 : b0 < 2^(l+2)) (hWv : W + (b0 : ℤ) = h)
    (hW1 : x W b0 = true) (hW2 : x W (b0 + 2^m - 2^(l+2)) = true)
    (hWr : b0 < 2^(l+1) ∨ 3 * 2^l < b0) :
    x h (2^l - 1) = true := by
  have e1 : (2:ℕ)^(l+1) = 2*2^l := by ring
  have e2 : (2:ℕ)^(l+2) = 4*2^l := by ring
  have hE0 : 0 < 2^l := by positivity
  have hDm : 8 * 2^l ≤ 2^m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show l + 3 ≤ m by omega)
    rw [show (2:ℕ)^(l+3) = 8*2^l by ring] at this
    exact this
  have hlast : ∀ u : ℤ, x u (2^m - 1) = true := by
    intro u
    have hh := hexact 0 (by omega) u
    simp at hh
    exact hh.2
  have hp1 : ∀ (q : ℤ) (b : ℕ), b < 2^(l+1) →
      (b < 2^l → x q (b + 2^m - 2^(l+1)) = true → x q b = true) ∧
      (2^l ≤ b → x q b = true → x q (b + 2^m - 2^(l+1)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (l+1) (by omega) (by omega) (x q) (htight q) b hh
  have hp2 : ∀ (q : ℤ) (b : ℕ), b < 2^(l+2) →
      (b < 2^(l+1) → x q (b + 2^m - 2^(l+2)) = true → x q b = true) ∧
      (2^(l+1) ≤ b → x q b = true → x q (b + 2^m - 2^(l+2)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (l+2) (by omega) (by omega) (x q) (htight q) b hh
  have hown1 := rt1h_own m x hexact (l+1) (by omega)
  have hown2 := rt1h_own m x hexact (l+2) (by omega)
  have hcov := hcover
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^l := ⟨_, rfl⟩
  obtain ⟨Dm, hDd⟩ : ∃ Dm : ℕ, Dm = 2^m := ⟨_, rfl⟩
  rw [← hE] at e1 e2 hE0 hDm hWr hS2 ⊢
  rw [e1] at hp1 hown1 hb hS1 hS2 hWr
  rw [e1, e2] at hp2
  rw [e2] at hown2 hb0 hW2
  rw [← hE] at hp1
  rw [← hDd] at hp1 hp2 hown1 hown2 hDm hb hS2 hW2 hcov hlast
  obtain ⟨S, hSd⟩ : ∃ S : ℤ, S = h - ((2*E : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hSd] at hS1 hS2
  have hb1 : x h (2*E - 1) = true := (hp2 h (2*E - 1) (by omega)).1 (by omega)
    (by rwa [show 2*E - 1 + Dm - 4*E = Dm - 2*E - 1 by omega])
  have hS3 : x S (E - 1) = true := (hp1 S (E - 1) (by omega)).1 (by omega)
    (by rwa [show E - 1 + Dm - 2*E = Dm - E - 1 by omega])
  obtain ⟨a, ha, hu1, hu2⟩ := hcov (Dm - 3*E) (by omega) (by omega) (h + (E : ℤ) - 1)
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = h + (E : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c1 : a < E
  · have u := (hp2 U (a + E) (by omega)).1 (by omega)
      (by rwa [show a + E + Dm - 4*E = a + (Dm - 3*E) by omega])
    have hUh := hown2 U h (a + E) (a + (Dm - 3*E)) (2*E - 1) (Dm - 2*E - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hb1 hb
    rw [hUh] at hu1
    rwa [show E - 1 = a by omega]
  exfalso
  by_cases c2 : a < 2*E
  · have u := (hp1 U (a - E) (by omega)).1 (by omega)
      (by rwa [show a - E + Dm - 2*E = a + (Dm - 3*E) by omega])
    have := hown1 U S (a - E) (a + (Dm - 3*E)) (2*E - 1) (Dm - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hS1 (hlast S)
    omega
  have u := (hp2 U a (by omega)).2 (by omega) hu1
  obtain ⟨a', ha', hv1, hv2⟩ := hcov (Dm - 3*E - 1) (by omega) (by omega) h
  obtain ⟨V, hV⟩ : ∃ V : ℤ, V = h - (a' : ℤ) := ⟨_, rfl⟩
  rw [← hV] at hv1 hv2
  by_cases d1 : 2*E ≤ a'
  · have v := (hp2 V a' (by omega)).2 d1 hv1
    have := hown2 V W a' (a' + Dm - 4*E) b0 (b0 + Dm - 4*E)
      (by omega) hb0 rfl rfl (by omega) hv1 v hW1 hW2
    omega
  by_cases d2 : a' < E + 1
  · have v := (hp2 V (a' + E - 1) (by omega)).1 (by omega)
      (by rwa [show a' + E - 1 + Dm - 4*E = a' + (Dm - 3*E - 1) by omega])
    have := hown2 V U (a' + E - 1) (a' + (Dm - 3*E - 1)) a (a + Dm - 4*E)
      (by omega) (by omega) (by omega) rfl (by omega) v hv2 hu1 u
    omega
  · have v := (hp1 V (a' - E - 1) (by omega)).1 (by omega)
      (by rwa [show a' - E - 1 + Dm - 2*E = a' + (Dm - 3*E - 1) by omega])
    have := hown1 V S (a' - E - 1) (a' + (Dm - 3*E - 1)) (E - 1) (Dm - E - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) v hv2 hS3 hS2
    omega
