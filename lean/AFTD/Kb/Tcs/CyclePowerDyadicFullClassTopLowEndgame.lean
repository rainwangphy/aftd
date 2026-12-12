import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_full_class_top_low_endgame

Topic: combinatorics   Node: 7e8e2de1972c

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let G = 2^j, H = 4G, D = 8G = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < H/2 and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Suppose also (h2) the class rooted at p + H/2 does not contain the offset H - 1, and (h3) the class rooted at p + H contains the offsets 2^l - 1 for 1 <= l <= j+1. Then a contradiction follows (False).
-/

theorem cycle_power_dyadic_full_class_top_low_endgame (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1))
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true)
    (h2 : x (p + ((2^(j+1) : ℕ) : ℤ)) (2^(j+2) - 1) = false)
    (h3 : ∀ l, 1 ≤ l → l ≤ j+1 → x (p + ((2^(j+2) : ℕ) : ℤ)) (2^l - 1) = true) :
    False := by
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have hG0 : 0 < 2^j := by positivity
  have hp2 : ∀ (q : ℤ) (b : ℕ), b < 2^(j+2) →
      (b < 2^(j+1) → x q (b + 2^(j+3) - 2^(j+2)) = true → x q b = true) ∧
      (2^(j+1) ≤ b → x q b = true → x q (b + 2^(j+3) - 2^(j+2)) = true) := fun q b h =>
    cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q) b h
  have hp1 : ∀ (q : ℤ) (b : ℕ), b < 2^(j+1) →
      (b < 2^j → x q (b + 2^(j+3) - 2^(j+1)) = true → x q b = true) ∧
      (2^j ≤ b → x q b = true → x q (b + 2^(j+3) - 2^(j+1)) = true) := fun q b h =>
    cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q) b h
  have hfull' := hfull
  have hcov := hcover
  have hpar := fun (k : ℕ) (hk : k ≤ j) (q : ℤ) (a : ℕ) (ha : a < 2^(k+1)) =>
    cycle_power_dyadic_tight_class_parent (j+3) (k+1) (by omega) (by omega) (x q) (htight q) a ha
  simp only [Nat.add_sub_cancel] at hpar
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2^j := ⟨_, rfl⟩
  rw [← hG] at e1 e2 e3 hG0
  rw [e1] at hr
  rw [e2] at hT
  rw [e1, e2] at h2
  rw [e1, e2, e3] at hp2
  rw [e1, e3] at hp1
  rw [← hG] at hp1
  rw [e3] at hfull' hcov
  obtain ⟨T, hTd⟩ : ∃ T : ℤ, T = p + (r : ℤ) := ⟨_, rfl⟩
  rw [← hTd] at hT
  obtain ⟨S, hSd⟩ : ∃ S : ℤ, S = p + ((2 * G : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hSd] at h2
  have hTp : x T (4*G - r + 4*G) = true := by
    have := (hp2 T (4*G - r) (by omega)).2 (by omega) hT
    rwa [show 4*G - r + 8*G - 4*G = 4*G - r + 4*G by omega] at this
  -- Step A: the pair (p+6G-1, p+8G) is covered by a class U1 rooted in (p+4G, p+6G-1],
  -- which owns the top pair at p+8G
  have stepA : ∃ (a1 : ℕ) (U1 : ℤ), a1 + 1 < 2*G ∧ U1 = p + ((6*G : ℕ) : ℤ) - 1 - (a1 : ℤ) ∧
      x U1 (a1 + 2*G + 1) = true ∧ x U1 (a1 + 6*G + 1) = true := by
    obtain ⟨a1, ha1, hu1, hu2⟩ := hcov (2*G + 1) (by omega) (by omega) (p + ((6*G : ℕ) : ℤ) - 1)
    obtain ⟨U1, hU1⟩ : ∃ U1 : ℤ, U1 = p + ((6*G : ℕ) : ℤ) - 1 - (a1 : ℤ) := ⟨_, rfl⟩
    rw [← hU1] at hu1 hu2
    by_cases cA1 : 4*G ≤ a1
    · exfalso
      have u := (hp2 U1 (a1 - 4*G) (by omega)).1 (by omega)
        (by rwa [show a1 - 4*G + 8*G - 4*G = a1 by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U1 p (a1 - 4*G) a1 (2*G - 1) (6*G - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu1
        (hfull' _ (by omega)) (hfull' _ (by omega))
      omega
    by_cases cA2 : a1 = 4*G - 1
    · exfalso
      have hUS : U1 = S := by omega
      rw [hUS, cA2, h2] at hu1
      exact absurd hu1 (by simp)
    by_cases cA3 : 2*G ≤ a1 + 1
    · exfalso
      have u := (hp2 U1 (a1 + 1 - 2*G) (by omega)).1 (by omega)
        (by rwa [show a1 + 1 - 2*G + 8*G - 4*G = a1 + (2*G + 1) by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U1 T (a1 + 1 - 2*G) (a1 + (2*G + 1))
        (4*G - r) (4*G - r + 4*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hT hTp
      omega
    · refine ⟨a1, U1, by omega, hU1, by rwa [show a1 + 2*G + 1 = a1 + (2*G + 1) by omega], ?_⟩
      have := (hp2 U1 (a1 + (2*G + 1)) (by omega)).2 (by omega) hu2
      rwa [show a1 + (2*G + 1) + 8*G - 4*G = a1 + 6*G + 1 by omega] at this
  obtain ⟨a1, U1, ha1, hU1, hw1, hw2⟩ := stepA
  -- Step B: the pair (p+6G, p+8G) is covered by the same class, so U1 contains the vertex p+6G
  have stepB : x U1 (a1 + 1) = true := by
    obtain ⟨a2, ha2, hv1, hv2⟩ := hcov (2*G) (by omega) (by omega) (p + ((6*G : ℕ) : ℤ))
    obtain ⟨U2, hU2⟩ : ∃ U2 : ℤ, U2 = p + ((6*G : ℕ) : ℤ) - (a2 : ℤ) := ⟨_, rfl⟩
    rw [← hU2] at hv1 hv2
    by_cases cB1 : 4*G ≤ a2
    · exfalso
      have u := (hp2 U2 (a2 - 4*G) (by omega)).1 (by omega)
        (by rwa [show a2 - 4*G + 8*G - 4*G = a2 by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U2 p (a2 - 4*G) a2 (2*G) (6*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hv1
        (hfull' _ (by omega)) (hfull' _ (by omega))
      omega
    by_cases cB2 : 2*G ≤ a2
    · exfalso
      have u := (hp2 U2 (a2 - 2*G) (by omega)).1 (by omega)
        (by rwa [show a2 - 2*G + 8*G - 4*G = a2 + 2*G by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U2 T (a2 - 2*G) (a2 + 2*G)
        (4*G - r) (4*G - r + 4*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hv2 hT hTp
      omega
    · have u := (hp2 U2 (a2 + 2*G) (by omega)).2 (by omega) hv2
      have hUU := rt1h_own (j+3) x hexact (j+2) (by omega) U2 U1 (a2 + 2*G) (a2 + 2*G + 8*G - 4*G)
        (a1 + 2*G + 1) (a1 + 6*G + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hv2 u hw1 hw2
      have ha : a2 = a1 + 1 := by omega
      rw [hUU, ha] at hv1
      exact hv1
  -- Step C: the pair (p+8G-1, p+12G) has no coverer
  obtain ⟨a3, ha3, hz1, hz2⟩ := hcov (4*G + 1) (by omega) (by omega) (p + ((8*G : ℕ) : ℤ) - 1)
  obtain ⟨U3, hU3⟩ : ∃ U3 : ℤ, U3 = p + ((8*G : ℕ) : ℤ) - 1 - (a3 : ℤ) := ⟨_, rfl⟩
  rw [← hU3] at hz1 hz2
  by_cases cC1 : a3 + 1 < 2*G
  · have u := (hp2 U3 (a3 + 1) (by omega)).1 (by omega)
      (by rwa [show a3 + 1 + 8*G - 4*G = a3 + (4*G + 1) by omega])
    have := rt1h_own (j+3) x hexact (j+2) (by omega) U3 U1 (a3 + 1) (a3 + (4*G + 1))
      (a1 + 2*G + 1) (a1 + 6*G + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hz2 hw1 hw2
    omega
  by_cases cC2 : a3 + 1 = 2*G
  · have hz6 : x U3 (6*G) = true := by rwa [show a3 + (4*G + 1) = 6*G by omega] at hz2
    have u := (hp1 U3 0 (by omega)).1 hG0 (by rwa [show 0 + 8*G - 2*G = 6*G by omega])
    have := rt1h_own (j+3) x hexact (j+1) (by omega) U3 U1 0 (6*G) (a1 + 1) (a1 + 6*G + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hz6 stepB hw2
    omega
  · -- U3 is rooted at p+4G+s with 1 ≤ s < 2G and contains the vertex p+8G-1
    have u := (hp2 U3 a3 (by omega)).2 (by omega) hz1
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 4*G - 1 - a3 := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by omega
    have hs2 : s < 2*G := by omega
    obtain ⟨k, hk1, hk2⟩ : ∃ k, 2^k ≤ s ∧ s < 2^(k+1) :=
      ⟨Nat.log 2 s, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) s⟩
    have hkj : k < j + 1 := by
      refine (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ?_
      have : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
      omega
    have hI : (2:ℕ)^(k+1) = 2*2^k := by ring
    have hle : 2^(k+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hj1 : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
    have hD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
    have hH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
    have hk0 : 0 < 2^k := by positivity
    have hb := (hpar k (by omega) U3 (2^(k+1) - 1 - s) (by omega)).1 (by omega)
      (by rwa [show 2^(k+1) - 1 - s + 2^(j+3) - 2^(k+1) = a3 + 8*G - 4*G by omega])
    have hV1 := h3 (k+1) (by omega) (by omega)
    have hV2 := (hpar k (by omega) (p + ((2^(j+2) : ℕ) : ℤ)) (2^(k+1) - 1) (by omega)).2 (by omega) hV1
    have := rt1h_own (j+3) x hexact (k+1) (by omega) U3 (p + ((2^(j+2) : ℕ) : ℤ))
      (2^(k+1) - 1 - s) (a3 + 8*G - 4*G) (2^(k+1) - 1) (2^(k+1) - 1 + 2^(j+3) - 2^(k+1))
      (by omega) (by omega) (by omega) rfl (by omega) hb u hV1 hV2
    omega
