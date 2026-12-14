import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_corner_descends_within_class_far_owner

Topic: combinatorics   Node: 1d7f6b5b2b6d

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-14); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight m of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let k + 4 <= m and write E = 2^k. Suppose the class rooted at h contains the offset D - 4E - 1 (hence 4E - 1), the class rooted at h - 4E contains the offsets 3E - 1 and 4E - 1, and the class rooted at h - 6E contains the offset 6E (the vertex h; hence also D - 2E, so it owns the rank-(k+3) pair whose left vertex is h). Then the class rooted at h contains the offset 2E - 1. (No full class is assumed. This is the corner descent from 4E - 1 to 2E - 1 in the one owner position, b0 = 6E, that cycle_power_dyadic_corner_descends_within_class leaves out.)
-/

theorem cycle_power_dyadic_corner_descends_within_class_far_owner (m k : ℕ) (hk : k + 4 ≤ m)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h : ℤ) (hb : x h (2^m - 4*2^k - 1) = true)
    (hS1 : x (h - ((4*2^k : ℕ) : ℤ)) (3*2^k - 1) = true)
    (hS2 : x (h - ((4*2^k : ℕ) : ℤ)) (4*2^k - 1) = true)
    (hW : x (h - ((6*2^k : ℕ) : ℤ)) (6*2^k) = true) :
    x h (2*2^k - 1) = true := by
  have e1 : (2:ℕ)^(k+1) = 2*2^k := by ring
  have e2 : (2:ℕ)^(k+2) = 4*2^k := by ring
  have e3 : (2:ℕ)^(k+3) = 8*2^k := by ring
  have hE0 : 0 < 2^k := by positivity
  have hDm : 16 * 2^k ≤ 2^m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    rw [show (2:ℕ)^(k+4) = 16*2^k by ring] at this
    exact this
  have hlast : ∀ u : ℤ, x u (2^m - 1) = true := by
    intro u
    have hh := hexact 0 (by omega) u
    simp at hh
    exact hh.2
  have hp1 : ∀ (q : ℤ) (b : ℕ), b < 2^(k+1) →
      (b < 2^k → x q (b + 2^m - 2^(k+1)) = true → x q b = true) ∧
      (2^k ≤ b → x q b = true → x q (b + 2^m - 2^(k+1)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (k+1) (by omega) (by omega) (x q) (htight q) b hh
  have hp2 : ∀ (q : ℤ) (b : ℕ), b < 2^(k+2) →
      (b < 2^(k+1) → x q (b + 2^m - 2^(k+2)) = true → x q b = true) ∧
      (2^(k+1) ≤ b → x q b = true → x q (b + 2^m - 2^(k+2)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (k+2) (by omega) (by omega) (x q) (htight q) b hh
  have hp3 : ∀ (q : ℤ) (b : ℕ), b < 2^(k+3) →
      (b < 2^(k+2) → x q (b + 2^m - 2^(k+3)) = true → x q b = true) ∧
      (2^(k+2) ≤ b → x q b = true → x q (b + 2^m - 2^(k+3)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (k+3) (by omega) (by omega) (x q) (htight q) b hh
  have hown1 := rt1h_own m x hexact (k+1) (by omega)
  have hown2 := rt1h_own m x hexact (k+2) (by omega)
  have hown3 := rt1h_own m x hexact (k+3) (by omega)
  have hcov := hcover
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^k := ⟨_, rfl⟩
  obtain ⟨Dm, hDd⟩ : ∃ Dm : ℕ, Dm = 2^m := ⟨_, rfl⟩
  rw [← hE] at e1 e2 e3 hE0 hDm hb hS1 hS2 hW ⊢
  rw [e1] at hp1 hown1
  rw [← hE] at hp1
  rw [e2, e1] at hp2
  rw [e3, e2] at hp3
  rw [e2] at hown2
  rw [e3] at hown3
  rw [← hDd] at hp1 hp2 hp3 hown1 hown2 hown3 hDm hb hcov hlast
  obtain ⟨S, hSd⟩ : ∃ S : ℤ, S = h - ((4*E : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hSd] at hS1 hS2
  obtain ⟨W, hWd⟩ : ∃ W : ℤ, W = h - ((6*E : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hWd] at hW
  have hb1 : x h (4*E - 1) = true := (hp3 h (4*E - 1) (by omega)).1 (by omega)
    (by rwa [show 4*E - 1 + Dm - 8*E = Dm - 4*E - 1 by omega])
  have hS3 : x S (Dm - E - 1) = true := by
    have := (hp2 S (3*E - 1) (by omega)).2 (by omega) hS1
    rwa [show 3*E - 1 + Dm - 4*E = Dm - E - 1 by omega] at this
  have hS4 : x S (E - 1) = true := (hp1 S (E - 1) (by omega)).1 (by omega)
    (by rwa [show E - 1 + Dm - 2*E = Dm - E - 1 by omega])
  have hW2 : x W (Dm - 2*E) = true := by
    have := (hp3 W (6*E) (by omega)).2 (by omega) hW
    rwa [show 6*E + Dm - 8*E = Dm - 2*E by omega] at this
  -- Step 1: the pair (h, h + D - 5E - 1) gives an owner of the rank-(k+3) pair at h + 3E - 1
  -- rooted in [h - E, h]
  have hO : ∃ (R : ℤ) (b : ℕ), b < 8*E ∧ R + (b : ℤ) = h + ((3*E : ℕ) : ℤ) - 1 ∧
      x R b = true ∧ x R (b + Dm - 8*E) = true ∧ h - ((E : ℕ) : ℤ) ≤ R := by
    obtain ⟨a2, ha2, hc1, hc2⟩ := hcov (Dm - 5*E - 1) (by omega) (by omega) h
    obtain ⟨V2, hV2⟩ : ∃ V2 : ℤ, V2 = h - (a2 : ℤ) := ⟨_, rfl⟩
    rw [← hV2] at hc1 hc2
    by_cases c1 : a2 ≤ E
    · have u := (hp3 V2 (3*E - 1 + a2) (by omega)).1 (by omega)
        (by rwa [show 3*E - 1 + a2 + Dm - 8*E = a2 + (Dm - 5*E - 1) by omega])
      refine ⟨V2, 3*E - 1 + a2, by omega, by omega, u, ?_, by omega⟩
      rwa [show 3*E - 1 + a2 + Dm - 8*E = a2 + (Dm - 5*E - 1) by omega]
    exfalso
    by_cases c2 : a2 ≤ 3*E
    · have u := (hp2 V2 (a2 - E - 1) (by omega)).1 (by omega)
        (by rwa [show a2 - E - 1 + Dm - 4*E = a2 + (Dm - 5*E - 1) by omega])
      have := hown2 V2 S (a2 - E - 1) (a2 + (Dm - 5*E - 1)) (3*E - 1) (Dm - E - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hc2 hS1 hS3
      omega
    by_cases c3 : a2 ≤ 4*E
    · have u := (hp1 V2 (a2 - 3*E - 1) (by omega)).1 (by omega)
        (by rwa [show a2 - 3*E - 1 + Dm - 2*E = a2 + (Dm - 5*E - 1) by omega])
      have e := hown1 V2 S (a2 - 3*E - 1) (a2 + (Dm - 5*E - 1)) (E - 1) (Dm - E - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hc2 hS4 hS3
      have ha : a2 = 4*E := by omega
      rw [e, ha] at hc1
      have v := (hp3 S (4*E) (by omega)).2 (by omega) hc1
      have := hown3 S W (4*E) (4*E + Dm - 8*E) (6*E) (Dm - 2*E)
        (by omega) (by omega) rfl (by omega) (by omega) hc1 v hW hW2
      omega
    · have v := (hp3 V2 a2 (by omega)).2 (by omega) hc1
      have := hown3 V2 W a2 (a2 + Dm - 8*E) (6*E) (Dm - 2*E)
        (by omega) (by omega) rfl (by omega) (by omega) hc1 v hW hW2
      omega
  obtain ⟨R, bR, hbR, hRv, hR1, hR2, hRlo⟩ := hO
  -- Step 2: the pair (h + 3E - 1, h + D - 4E - 1) puts 3E - 1 into the class at h
  have hP1 : x h (3*E - 1) = true := by
    obtain ⟨a1, ha1, hd1, hd2⟩ := hcov (Dm - 7*E) (by omega) (by omega) (h + ((3*E : ℕ) : ℤ) - 1)
    obtain ⟨U1, hU1⟩ : ∃ U1 : ℤ, U1 = h + ((3*E : ℕ) : ℤ) - 1 - (a1 : ℤ) := ⟨_, rfl⟩
    rw [← hU1] at hd1 hd2
    by_cases c1 : a1 < 3*E
    · have u := (hp3 U1 (a1 + E) (by omega)).1 (by omega)
        (by rwa [show a1 + E + Dm - 8*E = a1 + (Dm - 7*E) by omega])
      have e := hown3 U1 h (a1 + E) (a1 + (Dm - 7*E)) (4*E - 1) (Dm - 4*E - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hd2 hb1 hb
      rw [e] at hd1
      rwa [show a1 = 3*E - 1 by omega] at hd1
    exfalso
    by_cases c2 : a1 < 4*E
    · have u := (hp2 U1 (a1 - 3*E) (by omega)).1 (by omega)
        (by rwa [show a1 - 3*E + Dm - 4*E = a1 + (Dm - 7*E) by omega])
      have := hown2 U1 S (a1 - 3*E) (a1 + (Dm - 7*E)) (4*E - 1) (Dm - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hd2 hS2 (hlast S)
      omega
    · have v := (hp3 U1 a1 (by omega)).2 (by omega) hd1
      have := hown3 U1 R a1 (a1 + Dm - 8*E) bR (bR + Dm - 8*E)
        (by omega) hbR rfl rfl (by omega) hd1 v hR1 hR2
      omega
  have hP2 : x h (Dm - E - 1) = true := by
    have := (hp2 h (3*E - 1) (by omega)).2 (by omega) hP1
    rwa [show 3*E - 1 + Dm - 4*E = Dm - E - 1 by omega] at this
  have hP3 : x h (E - 1) = true := (hp1 h (E - 1) (by omega)).1 (by omega)
    (by rwa [show E - 1 + Dm - 2*E = Dm - E - 1 by omega])
  -- Step 3: the pair (h + 2E - 1, h + D - E - 1)
  obtain ⟨a4, ha4, hf1, hf2⟩ := hcov (Dm - 3*E) (by omega) (by omega) (h + ((2*E : ℕ) : ℤ) - 1)
  obtain ⟨U4, hU4⟩ : ∃ U4 : ℤ, U4 = h + ((2*E : ℕ) : ℤ) - 1 - (a4 : ℤ) := ⟨_, rfl⟩
  rw [← hU4] at hf1 hf2
  by_cases c1 : a4 < E
  · exfalso
    have u := (hp2 U4 (a4 + E) (by omega)).1 (by omega)
      (by rwa [show a4 + E + Dm - 4*E = a4 + (Dm - 3*E) by omega])
    have := hown2 U4 h (a4 + E) (a4 + (Dm - 3*E)) (3*E - 1) (Dm - E - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hf2 hP1 hP2
    omega
  by_cases c2 : a4 < 2*E
  · have u := (hp1 U4 (a4 - E) (by omega)).1 (by omega)
      (by rwa [show a4 - E + Dm - 2*E = a4 + (Dm - 3*E) by omega])
    have e := hown1 U4 h (a4 - E) (a4 + (Dm - 3*E)) (E - 1) (Dm - E - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hf2 hP3 hP2
    rw [e] at hf1
    rwa [show a4 = 2*E - 1 by omega] at hf1
  exfalso
  have v := (hp2 U4 a4 (by omega)).2 (by omega) hf1
  have w := (hp1 U4 (a4 - 2*E) (by omega)).1 (by omega)
    (by rwa [show a4 - 2*E + Dm - 2*E = a4 + Dm - 4*E by omega])
  -- Step 4: the pair (h - 1, h + D - 3E - 1) has no coverer
  obtain ⟨a3, ha3, hg1, hg2⟩ := hcov (Dm - 3*E) (by omega) (by omega) (h - 1)
  obtain ⟨U3, hU3⟩ : ∃ U3 : ℤ, U3 = h - 1 - (a3 : ℤ) := ⟨_, rfl⟩
  rw [← hU3] at hg1 hg2
  by_cases d1 : 2*E ≤ a3
  · have v3 := (hp2 U3 a3 (by omega)).2 (by omega) hg1
    have := hown2 U3 S a3 (a3 + Dm - 4*E) (4*E - 1) (Dm - 1)
      (by omega) (by omega) rfl (by omega) (by omega) hg1 v3 hS2 (hlast S)
    omega
  by_cases d2 : E ≤ a3
  · have v3 := (hp1 U3 a3 (by omega)).2 (by omega) hg1
    have := hown1 U3 U4 a3 (a3 + Dm - 2*E) (a4 - 2*E) (a4 + Dm - 4*E)
      (by omega) (by omega) rfl (by omega) (by omega) hg1 v3 w v
    omega
  · have u3 := (hp2 U3 (a3 + E) (by omega)).1 (by omega)
      (by rwa [show a3 + E + Dm - 4*E = a3 + (Dm - 3*E) by omega])
    have v3 := (hp1 U3 (a3 + E) (by omega)).2 (by omega) u3
    have := hown1 U3 h (a3 + E) (a3 + E + Dm - 2*E) (E - 1) (Dm - E - 1)
      (by omega) (by omega) rfl (by omega) (by omega) u3 v3 hP3 hP2
    omega
