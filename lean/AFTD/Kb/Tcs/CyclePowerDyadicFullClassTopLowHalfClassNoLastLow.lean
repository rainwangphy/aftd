import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChain

/-!
# cycle_power_dyadic_full_class_top_low_half_class_no_last_low

Topic: combinatorics   Node: cd5207605f9d

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let G = 2^j, H = 4G, D = 8G = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r <= G and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then the class rooted at p + H/2 does not contain the offset H - 1.
-/

theorem cycle_power_dyadic_full_class_top_low_half_class_no_last_low (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 2^j)
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    x (p + ((2^(j+1) : ℕ) : ℤ)) (2^(j+2) - 1) = false := by
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have hG0 : 0 < 2^j := by positivity
  have hch := cycle_power_dyadic_full_class_top_low_dyadic_chain j x htight hexact hcover p hfull
    r hr1 (by omega) hT (j+1) le_rfl
  have hzero : ∀ q : ℤ, x q 0 = true := by
    intro q
    have h := hexact 0 (by omega) q
    simp at h
    exact h.1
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
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2^j := ⟨_, rfl⟩
  rw [← hG] at e1 e2 e3 hG0 hr
  rw [e2] at hT
  rw [e1, e3] at hch
  rw [e1, e2, e3] at hp2
  rw [e1, e3] at hp1
  rw [← hG] at hp1
  rw [e3] at hfull' hcov
  rw [e1, e2]
  obtain ⟨T, hTd⟩ : ∃ T : ℤ, T = p + (r : ℤ) := ⟨_, rfl⟩
  rw [← hTd] at hT
  obtain ⟨S, hSd⟩ : ∃ S : ℤ, S = p + ((2 * G : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hSd] at hch ⊢
  obtain ⟨hS1, hS2⟩ := hch
  by_contra hne
  have hS : x S (4*G - 1) = true := by
    cases h : x S (4*G - 1)
    · exact absurd h hne
    · rfl
  have hTp : x T (4*G - r + 4*G) = true := by
    have := (hp2 T (4*G - r) (by omega)).2 (by omega) hT
    rwa [show 4*G - r + 8*G - 4*G = 4*G - r + 4*G by omega] at this
  -- S owns the top pair at p+6G-1 and the rank-(j+1) pair at p+4G-1
  have hS8 : x S (8*G - 1) = true := by
    have := (hp2 S (4*G - 1) (by omega)).2 (by omega) hS
    rwa [show 4*G - 1 + 8*G - 4*G = 8*G - 1 by omega] at this
  -- Step 1: the pair (p+4G, p+10G-1) is covered by a class V rooted in (p+2G, p+3G)
  have step1 : ∃ (a0 : ℕ) (V : ℤ), G < a0 ∧ a0 < 2*G ∧ V = p + ((4*G : ℕ) : ℤ) - (a0 : ℤ) ∧
      x V a0 = true ∧ x V (a0 + 6*G) = true := by
    obtain ⟨a, ha, hu1, hu2⟩ := hcov (6*G - 1) (by omega) (by omega) (p + ((4*G : ℕ) : ℤ))
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((4*G : ℕ) : ℤ) - (a : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : a = 2*G
    · exfalso
      have u := (hp2 U a (by omega)).2 (by omega) hu1
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U T a (a + 8*G - 4*G)
        (4*G - r) (4*G - r + 4*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) hu1 u hT hTp
      omega
    by_cases c2 : a = 0
    · exfalso
      have u := (hp2 U (2*G - 1) (by omega)).1 (by omega)
        (by rwa [show 2*G - 1 + 8*G - 4*G = a + (6*G - 1) by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U S (2*G - 1) (a + (6*G - 1))
        (4*G - 1) (8*G - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hS hS8
      omega
    by_cases c3 : a ≤ G
    · exfalso
      have u := (hp1 U (a - 1) (by omega)).1 (by omega)
        (by rwa [show a - 1 + 8*G - 2*G = a + (6*G - 1) by omega])
      have := rt1h_own (j+3) x hexact (j+1) (by omega) U S (a - 1) (a + (6*G - 1))
        (2*G - 1) (8*G - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hS1 hS8
      omega
    · refine ⟨a, U, by omega, by omega, hU, hu1, ?_⟩
      have := (hp1 U a (by omega)).2 (by omega) hu1
      rwa [show a + 8*G - 2*G = a + 6*G by omega] at this
  obtain ⟨a0, V, ha01, ha02, hV, hVa, hVb⟩ := step1
  -- Step 2: the pair (p+5G, p+10G-1) is covered by a class W rooted in [p+2G, p+3G]
  -- that owns the top pair at p+5G
  have step2 : ∃ (aw : ℕ) (W : ℤ), 2*G ≤ aw ∧ aw < 4*G ∧ W = p + ((5*G : ℕ) : ℤ) - (aw : ℤ) ∧
      x W aw = true ∧ x W (aw + 4*G) = true := by
    obtain ⟨a, ha, hu1, hu2⟩ := hcov (5*G - 1) (by omega) (by omega) (p + ((5*G : ℕ) : ℤ))
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((5*G : ℕ) : ℤ) - (a : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : 2*G ≤ a
    · refine ⟨a, U, c1, by omega, hU, hu1, ?_⟩
      have := (hp2 U a (by omega)).2 c1 hu1
      rwa [show a + 8*G - 4*G = a + 4*G by omega] at this
    exfalso
    by_cases c2 : G < a
    · have u := (hp1 U (a - G - 1) (by omega)).1 (by omega)
        (by rwa [show a - G - 1 + 8*G - 2*G = a + (5*G - 1) by omega])
      have := rt1h_own (j+3) x hexact (j+1) (by omega) U S (a - G - 1) (a + (5*G - 1))
        (2*G - 1) (8*G - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hS1 hS8
      omega
    · have u := (hp2 U (a + G - 1) (by omega)).1 (by omega)
        (by rwa [show a + G - 1 + 8*G - 4*G = a + (5*G - 1) by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U S (a + G - 1) (a + (5*G - 1))
        (4*G - 1) (8*G - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hS hS8
      omega
  obtain ⟨aw, W, haw1, haw2, hW, hWa, hWb⟩ := step2
  -- Step 3: the pair (p+4G, p+9G) is covered by V, so V contains the vertex p+3G
  have step3 : x V (a0 - G) = true := by
    obtain ⟨a, ha, hu1, hu2⟩ := hcov (5*G) (by omega) (by omega) (p + ((4*G : ℕ) : ℤ))
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((4*G : ℕ) : ℤ) - (a : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : 2*G ≤ a
    · exfalso
      have u := (hp2 U a (by omega)).2 c1 hu1
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U T a (a + 8*G - 4*G)
        (4*G - r) (4*G - r + 4*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) hu1 u hT hTp
      omega
    by_cases c2 : a < G
    · exfalso
      have u := (hp2 U (a + G) (by omega)).1 (by omega)
        (by rwa [show a + G + 8*G - 4*G = a + 5*G by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U W (a + G) (a + 5*G) aw (aw + 4*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hWa hWb
      omega
    · have u := (hp1 U a (by omega)).2 (by omega) hu1
      have hUV := rt1h_own (j+3) x hexact (j+1) (by omega) U V a (a + 8*G - 2*G) a0 (a0 + 6*G)
        (by omega) (by omega) (by omega) (by omega) (by omega) hu1 u hVa hVb
      have haa : a = a0 := by omega
      have u2 := (hp1 U (a - G) (by omega)).1 (by omega)
        (by rwa [show a - G + 8*G - 2*G = a + 5*G by omega])
      rw [hUV, haa] at u2
      exact u2
  -- Step 4: the pair (p+4G-1, p+10G) has no coverer
  obtain ⟨a, ha, hu1, hu2⟩ := hcov (6*G + 1) (by omega) (by omega) (p + ((4*G : ℕ) : ℤ) - 1)
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((4*G : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c1 : G ≤ a
  · have u := (hp1 U a (by omega)).2 c1 hu1
    have := rt1h_own (j+3) x hexact (j+1) (by omega) U S a (a + 8*G - 2*G) (2*G - 1) (8*G - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hu1 u hS1 hS8
    omega
  by_cases c2 : a + 1 < G
  · have u := (hp1 U (a + 1) (by omega)).1 (by omega)
      (by rwa [show a + 1 + 8*G - 2*G = a + (6*G + 1) by omega])
    have := rt1h_own (j+3) x hexact (j+1) (by omega) U V (a + 1) (a + (6*G + 1)) a0 (a0 + 6*G)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hVa hVb
    omega
  · have := rt1h_own (j+3) x hexact j (by omega) U V 0 (a + (6*G + 1)) (a0 - G) (a0 + 6*G)
      (by omega) (by omega) (by omega) (by omega) (by omega) (hzero U) hu2 step3 hVb
    omega
