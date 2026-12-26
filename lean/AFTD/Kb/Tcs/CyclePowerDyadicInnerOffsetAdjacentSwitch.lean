import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionMiddleFull
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion
import AFTD.Kb.Tcs.CyclePowerDyadicOuterBlocksCanonicalBetween
import AFTD.Kb.Tcs.CyclePowerDyadicHalfClassNoLastLowOfPair
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock
import AFTD.Kb.Tcs.CyclePowerDyadicLocalTopOwnerEndgame

/-!
# cycle_power_dyadic_inner_offset_adjacent_switch

Topic: combinatorics   Node: 6dd8a17b6e64

Provenance: helper lemma. OP-205, RT-1, IN-2665 (arXiv:2610.15635). Integer class model reduction for the cycle power problem. No vertex counts or periodicity used.

Consider a tight integer Boolean class model of width 8G where G = 2^j, with exact dyadic ownership and coverage at every ordinary distance from 1 to 8G−1. Let G ≥ 2. Assume that at width 4G if j ≥ 2, every class meeting the middle half of any such model contains both outer quarters or consists of its two outer eighths and the central quarter. Use coordinates relative to p. Let 2 ≤ r ≤ G and suppose the class at r contains 4G+1. Suppose no class at t in [2,2G+1] contains 6G+1. If a class at s in [1,2G] contains 6G, then s = G+1 and both classes at 1 and 2G+1 have full outer quarters. The class at G+1 contains 6G and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_local_top_owner_common_vertex (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (no : ∀ U : ℤ, ∀ a : ℕ, p < U →
      (U + (a:ℤ) = p + ((2^(j+1):ℕ):ℤ) - 1 ∨ U + (a:ℤ) = p + ((2^(j+1):ℕ):ℤ)) →
      x U a = true → x U (a+2^(j+2)) = true →
      x U (p+((2^(j+3):ℕ):ℤ)-U).toNat = true → False)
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
  rw [e3] at hcov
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
      exact no U1 (a1 - 4*G) (by omega) (Or.inl (by omega)) u
        (by rwa [show a1 - 4*G + 2^(j+2) = a1 by omega])
        (by rwa [show (p+((2^(j+3):ℕ):ℤ)-U1).toNat = a1+(2*G+1) by omega])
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
      exact no U2 (a2 - 4*G) (by omega) (Or.inr (by omega)) u
        (by rwa [show a2 - 4*G + 2^(j+2) = a2 by omega])
        (by rwa [show (p+((2^(j+3):ℕ):ℤ)-U2).toNat = a2+2*G by omega])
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

theorem cycle_power_dyadic_projected_high_anchor (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (s w : ℕ) (h1 : s+6*G ≤ w) (h2 : w < s+7*G)
    (X : x (p+(s:ℤ)) (w-s) = true) :
    let Y := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∀ c < G, x (p+(s:ℤ)) c = true ∧ x (p+(s:ℤ)) (c+7*G) = true) ∧
    (∀ q b, q < s → s ≤ b → b < q+G → Y q b → False) ∧
    (∀ q b, s < q → q+7*G ≤ b → b < s+8*G → Y q b → False) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  have h : cycle_power_dyadic_outer_projection (j+3) (j+1) (x (p+(s:ℤ))) (w-s-4*G) = true := by
    rw [cycle_power_dyadic_outer_projection, if_neg (show ¬ w-s-4*G < 2^(j+1) by omega),
      show w-s-4*G+2^(j+3)-2^(j+1+1)=w-s by omega]
    exact X
  have F := cycle_power_dyadic_outer_projection_middle_full j x htight hexact hcover ih hj
    (p+(s:ℤ)) (w-s-4*G) (by omega) (by omega) h
  rw [← hG] at F
  have A : ∀ b < 2^(j+3), (b < 2^j ∨ 7*2^j ≤ b) → x (p+(s:ℤ)) b = true := by
    intro b hb hw
    rcases hw with w|w
    · exact (F b (by omega)).1
    have y := (F (b-7*G) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 7*G ≤ b)] at y
  obtain ⟨R,L⟩ := rt1f_anchor j x htight hexact (p+(s:ℤ)) A
  refine ⟨F,?_,?_⟩
  · intro q b hq hb hbg hy
    have y := L (s-q) (by omega) (by omega) (b-q) (by omega) (by omega)
    rw [show p+(s:ℤ)-((s-q:ℕ):ℤ)=p+(q:ℤ) by omega] at y
    exact Bool.false_ne_true (y.symm.trans hy)
  intro q b hq hb hbg hy
  have y := R (q-s) (by omega) (by omega) (b-q) (by omega) (by omega)
  rw [show p+(s:ℤ)+((q-s:ℕ):ℤ)=p+(q:ℤ) by omega] at y
  exact Bool.false_ne_true (y.symm.trans hy)

theorem cycle_power_dyadic_inner_offset_double_quarters (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true)
    (no : ∀ t : ℕ, 2 ≤ t → t ≤ 2*G+1 → x (p+(t:ℤ)) (6*G+1-t) = true → False)
    (F : ∀ c < 2*G, x (p+1) c = true ∧ x (p+1) (c+6*G) = true)
    (D : ∀ c < 2*G, x (p+((2*G+1:ℕ):ℤ)) c = true ∧ x (p+((2*G+1:ℕ):ℤ)) (c+6*G) = true) :
    x (p+((G+1:ℕ):ℤ)) (5*G-1) = true ∧ x (p+((G+1:ℕ):ℤ)) (7*G) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let P := p+1
  have T : x (P+((r-1:ℕ):ℤ)) (2^(j+2)-(r-1)) = true := by
    rw [show P+((r-1:ℕ):ℤ) = p+(r:ℤ) by unfold P; omega,
      show 2^(j+2)-(r-1)=4*G+1-r by omega]
    exact T4
  have B : ∀ c < 2^(j+1), x (P+((2^(j+1):ℕ):ℤ)) c = true ∧
      x (P+((2^(j+1):ℕ):ℤ)) (c+6*G) = true := by
    rw [show P+((2^(j+1):ℕ):ℤ) = p+((2*G+1:ℕ):ℤ) by unfold P; omega,eQ]
    exact D
  have pair : x (P+((2^(j+1):ℕ):ℤ)) (2^(j+1)-1) = true ∧
      x (P+((2^(j+1):ℕ):ℤ)) (2^(j+3)-2^(j+1)) = true := by
    exact ⟨(B _ (by omega)).1,by rw [show 2^(j+3)-2^(j+1)=0+6*G by omega]; exact (B 0 (by omega)).2⟩
  have M : ∀ a < G, x (p+((G+1:ℕ):ℤ)) a = true := by
    have C := cycle_power_dyadic_outer_blocks_canonical_between (j+2) j (by omega)
      x htight hexact hcover P
      (by
        intro a ha
        refine ⟨(F a (by omega)).1,?_⟩
        rw [show 2^(j+2+1)-1-a=2*G-1-a+6*G by omega]
        exact (F _ (by omega)).2)
      (by
        intro a ha
        rw [show P+(2:ℤ)^(j+1)=P+((2^(j+1):ℕ):ℤ) by push_cast; rfl]
        refine ⟨(B a (by omega)).1,?_⟩
        rw [show 2^(j+2+1)-1-a=2*G-1-a+6*G by omega]
        exact (B _ (by omega)).2)
      j le_rfl G (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega),hG])
    intro a ha
    have z := (C a (by omega)).1
    rwa [show P+(G:ℤ)=p+((G+1:ℕ):ℤ) by unfold P; omega,decide_eq_true (by omega : a<2^j)] at z
  by_contra bad
  apply cycle_power_dyadic_local_top_owner_common_vertex j x htight hexact hcover P _
    (r-1) (by omega) (by omega) T
    (cycle_power_dyadic_half_class_no_last_low_of_pair j x htight hexact hcover
       P (r-1) (by omega) (by omega) pair T)
    (cycle_power_dyadic_far_class_low_corners_of_first_block j x htight hexact hcover
       P (r-1) (by omega) (by omega) (fun a ha => (B a ha).1) T)
  intro U a hU h ua ub uc
  let s := (U-p).toNat
  have hu : U=p+(s:ℤ) := by unfold s; unfold P at *; omega
  unfold P at h hU uc
  rcases h with h|h
  · by_cases k : s ≤ G
    · have A := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
        G hG hg s (2*G) (by omega) (by omega) (by rwa [← hu,show 2*G-s=a by omega])).2
      apply A 1 s (by omega) le_rfl (by omega)
      rw [Nat.cast_one]
      exact (F _ (by omega)).1
    by_cases e : s = G+1
    · apply bad
      rw [← e, ← hu, show 5*G-1=a+2^(j+2) by omega,
        show 7*G=(p+1+((2^(j+3):ℕ):ℤ)-U).toNat by omega]
      exact ⟨ub,uc⟩
    have A := (cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg ih
      s (8*G+1) (by omega) (by omega)
      (by rwa [← hu, show 8*G+1-s=(p+1+((2^(j+3):ℕ):ℤ)-U).toNat by omega])).2.1
    exact A (G+1) s (by omega) le_rfl (by omega) (M _ (by omega))
  exact no s (by omega) (by omega) (by rwa [← hu,show 6*G+1-s=a+2^(j+2) by omega])

theorem cycle_power_dyadic_inner_offset_adjacent_switch (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true)
    (no : ∀ t : ℕ, 2 ≤ t → t ≤ 2*G+1 → x (p+(t:ℤ)) (6*G+1-t) = true → False)
    (s : ℕ) (hs : 0 < s) (hs' : s ≤ 2*G)
    (S6 : x (p+(s:ℤ)) (6*G-s) = true) :
    s = G+1 ∧
    (∀ c < 2*G, x (p+1) c = true ∧ x (p+1) (c+6*G) = true) ∧
    (∀ c < 2*G, x (p+((2*G+1:ℕ):ℤ)) c = true ∧ x (p+((2*G+1:ℕ):ℤ)) (c+6*G) = true) ∧
    x (p+((G+1:ℕ):ℤ)) (5*G-1) = true ∧ x (p+((G+1:ℕ):ℤ)) (7*G) = true := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨b,hb,l,u⟩ := hcover (4*G) (by omega) (by omega) (p+2*(G:ℤ)+1)
  have bh : 2*G ≤ b := by
    by_contra! h
    exact no (2*G+1-b) (by omega) (by omega)
      (by rwa [show p+((2*G+1-b:ℕ):ℤ)=p+2*(G:ℤ)+1-(b:ℤ) by omega,
        show 6*G+1-(2*G+1-b)=b+4*G by omega])
  obtain ⟨z,hz,hz',F⟩ := cycle_power_dyadic_top_switch_quarters j x htight hexact hcover G hG hg ih
    (p+2*(G:ℤ)) (p+2*(G:ℤ)+1) (by omega) (2*G-s) b (by omega) bh (by omega)
    (by rwa [show p+2*(G:ℤ)-((2*G-s:ℕ):ℤ)=p+(s:ℤ) by omega,
      show 2*G-s+4*G=6*G-s by omega]) l
  rw [show z=p+1 by omega] at F
  have A := (cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover p G hG hg
    1 (by rw [Nat.cast_one]; exact F)).2
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨c,hc,hc',C4,C8⟩ := cov (4*G) (8*G+1) (by omega) (by omega) (by omega)
  have ec : c = 2*G+1 := by
    by_cases h : c ≤ 2*G
    · have y := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) C4
      exact False.elim (A c (8*G) (by omega) (by omega) (by omega) y)
    by_contra h'
    have y := lH c (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) C8
    have t := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
    have := oH c r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) y C8 T4 t
    omega
  have D := cycle_power_dyadic_paired_corner_quarters j x htight hexact hcover G hG hg ih
    (p+((2*G+1:ℕ):ℤ))
    (by rw [← ec,show 2*G-1=4*G-c by omega]; exact C4)
    (by rw [← ec,show 6*G=8*G+1-c by omega]; exact C8)
  have V := cycle_power_dyadic_inner_offset_double_quarters j x htight hexact hcover p
    G hG hg ih r hr hr' T4 no F D
  refine ⟨?_,F,D,V⟩
  have W : x (p+((G+1:ℕ):ℤ)) (6*G-(G+1)) = true := by
    rw [show 6*G-(G+1)=5*G-1 by omega]
    exact V.1
  have L := lH s (2*G) (6*G) (by omega) (by omega) (by omega) (by omega) S6
  have R := lH (G+1) (2*G) (6*G) (by omega) (by omega) (by omega) (by omega) W
  exact oH s (G+1) (2*G) (6*G) (by omega) (by omega) (by omega) (by omega)
    (by omega) L S6 R W
