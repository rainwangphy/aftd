import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_full_class_right_near_half_no_top_low

Topic: combinatorics   Node: f5a8e78c51b6

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let G = 2^j, D = 8G = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let r < 2G and t be natural numbers with G + t < r. Then the class rooted at p + r does not contain the offset 4G - r + t (the vertex p + 4G + t = p + D/2 + t).
-/

theorem cycle_power_dyadic_full_class_right_near_half_no_top_low (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r t : ℕ) (hr : r < 2^(j+1)) (hrt : 2^j + t < r) :
    x (p + (r : ℤ)) (2^(j+2) - r + t) = false := by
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
  have hfa := hfull (2^(j+2) - 1) (by omega)
  have hfb := hfull (2^(j+3) - 1) (by omega)
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2^j := ⟨_, rfl⟩
  rw [← hG] at e1 e2 e3 hG0 hrt
  rw [e1] at hr
  rw [e1, e2, e3] at hp2
  rw [e1, e3] at hp1
  rw [← hG] at hp1
  rw [e2] at hfa
  rw [e3] at hfb
  rw [e2]
  have hc3 := hcover
  rw [e3] at hc3
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = p + (r : ℤ) := ⟨_, rfl⟩
  rw [← hT]
  by_contra hne
  have hx : x T (4*G - r + t) = true := by
    cases h : x T (4*G - r + t)
    · exact absurd h hne
    · rfl
  -- the class at T owns the top pair at p+4G+t and the next-rank pair at p+2G+t
  have hxp : x T (4*G - r + t + 4*G) = true := by
    have := (hp2 T (4*G - r + t) (by omega)).2 (by omega) hx
    rwa [show 4*G - r + t + 8*G - 4*G = 4*G - r + t + 4*G by omega] at this
  have hxb : x T (2*G - r + t) = true := by
    refine (hp1 T (2*G - r + t) (by omega)).1 (by omega) ?_
    rwa [show 2*G - r + t + 8*G - 2*G = 4*G - r + t + 4*G by omega]
  -- cover the pair (p+4G-1, p+8G+t)
  obtain ⟨a, ha, hu1, hu2⟩ := hc3 (4*G + t + 1) (by omega) (by omega) (p + ((4*G : ℕ) : ℤ) - 1)
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((4*G : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c1 : 2*G ≤ a
  · have u := (hp2 U a (by omega)).2 c1 hu1
    have := rt1h_own (j+3) x hexact (j+2) (by omega) U p a (a + 8*G - 4*G) (4*G - 1) (8*G - 1)
      (by omega) (by omega) (by omega) (by omega) (by push_cast at hU ⊢; omega) hu1 u hfa hfb
    push_cast at hU
    omega
  by_cases c2 : a + (4*G + t + 1) < 6*G
  · have u := (hp2 U (a + t + 1) (by omega)).1 (by omega)
      (by rwa [show a + t + 1 + 8*G - 4*G = a + (4*G + t + 1) by omega])
    have := rt1h_own (j+3) x hexact (j+2) (by omega) U T (a + t + 1) (a + (4*G + t + 1))
      (4*G - r + t) (4*G - r + t + 4*G)
      (by omega) (by omega) (by omega) (by omega) (by push_cast at hU ⊢; omega) u hu2 hx hxp
    push_cast at hU
    omega
  · have u := (hp1 U (a + (4*G + t + 1) - 6*G) (by omega)).1 (by omega)
      (by rwa [show a + (4*G + t + 1) - 6*G + 8*G - 2*G = a + (4*G + t + 1) by omega])
    have := rt1h_own (j+3) x hexact (j+1) (by omega) U T (a + (4*G + t + 1) - 6*G) (a + (4*G + t + 1))
      (2*G - r + t) (4*G - r + t + 4*G)
      (by omega) (by omega) (by omega) (by omega) (by push_cast at hU ⊢; omega) u hu2 hxb hxp
    push_cast at hU
    omega
