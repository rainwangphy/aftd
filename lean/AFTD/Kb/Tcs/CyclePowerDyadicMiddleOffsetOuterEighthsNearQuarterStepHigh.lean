import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_step_high

Topic: combinatorics   Node: 5f455ae5e84e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-09); no claim about the open problem itself.

Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). Let the class x p contain the whole far quarter [6G, 8G) (x p (i + 6G) = true for i < 2G) and the first eighth [0, G). Downward step at and above the middle of the near half: if 2G ≤ t+1 < 3G and x p contains offset t+1, then either x p contains offset t, or t+1 = 2G exactly and the class rooted at p - G contains the offsets 3G - 1 and 7G (the only coverer of the pair (p+2G-1, p+6G) that the argument does not exclude).
-/

theorem cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_step_high (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))
    (hfold : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) →
      (x p a || x p (a + 2^(j+3))) = true →
      (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧
        (x p (i + 3*2^(j+1)) || x p (i + 3*2^(j+1) + 2^(j+3))) = true) ∨
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ)
    (hquarter : ∀ i < 2^(j+2), x p (i + 3*2^(j+2)) = true)
    (heighth : ∀ i < 2^(j+1), x p i = true)
    (t : ℕ) (ht0 : 2^(j+2) ≤ t + 1) (ht1 : t + 1 < 3*2^(j+1)) (hxt : x p (t+1) = true) :
    x p t = true ∨ (t + 1 = 2^(j+2) ∧ x (p - ((2^(j+1) : ℕ) : ℤ)) (3*2^(j+1) - 1) = true ∧
      x (p - ((2^(j+1) : ℕ) : ℤ)) (7*2^(j+1)) = true) := by
  have h2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have h3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hD : (2:ℕ)^(j+4) = 8*2^(j+1) := by ring
  have hG : (2:ℕ)^(j+1) = 2*2^j := by ring
  have hhpos : 0 < 2^j := by positivity
  obtain ⟨gg, hg⟩ : ∃ gg, 2^(j+1) = gg := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh, 2^j = hh := ⟨_, rfl⟩
  have e3 : (2:ℕ)^(j+3) = 4*gg := by omega
  have hp3 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+3) →
      (b < 2^(j+2) → x r (b + 2^(j+4) - 2^(j+3)) = true → x r b = true) ∧
      (2^(j+2) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+3)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega) (by omega) (x r) (htight r) b h
  have hp2 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+2) →
      (b < 2^(j+1) → x r (b + 2^(j+4) - 2^(j+2)) = true → x r b = true) ∧
      (2^(j+1) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+2)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+2) (by omega) (by omega) (x r) (htight r) b h
  have hP1up : ∀ (r : ℤ) (b : ℕ), 2*gg ≤ b → b < 4*gg → x r b = true → x r (b + 4*gg) = true := by
    intro r b hb1 hb2 hx
    have := (hp3 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+3) = b + 4*gg by omega] at this
  have hP1dn : ∀ (r : ℤ) (b : ℕ), b < 2*gg → x r (b + 4*gg) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp3 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+3) = b + 4*gg by omega])
  have hP2dn : ∀ (r : ℤ) (b : ℕ), b < gg → x r (b + 6*gg) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp2 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+2) = b + 6*gg by omega])
  have hP2up : ∀ (r : ℤ) (b : ℕ), gg ≤ b → b < 2*gg → x r b = true → x r (b + 6*gg) = true := by
    intro r b hb1 hb2 hx
    have := (hp2 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+2) = b + 6*gg by omega] at this
  have hPgen : ∀ (r : ℤ) (i : ℕ), 1 ≤ i → i < j+4 → ∀ b, 2^(i-1) ≤ b → b < 2^i → x r b = true →
      x r (b + 2^(j+4) - 2^i) = true := by
    intro r i hi1 hi b hb1 hb2 hx
    exact ((cycle_power_dyadic_tight_class_parent (j+4) i hi1 hi (x r) (htight r)) b hb2).2 hb1 hx
  have hPgenDn : ∀ (r : ℤ) (i : ℕ), 1 ≤ i → i < j+4 → ∀ b, b < 2^(i-1) →
      x r (b + 2^(j+4) - 2^i) = true → x r b = true := by
    intro r i hi1 hi b hb1 hx
    have hb2 : b < 2^i := lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact ((cycle_power_dyadic_tight_class_parent (j+4) i hi1 hi (x r) (htight r)) b hb2).1 hb1 hx
  have hpow2 : ∀ i : ℕ, 1 ≤ i → 2^i = 2*2^(i-1) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
    simp [pow_succ]; ring
  have hq6 : ∀ i, i < 2*gg → x p (i + 6*gg) = true := by
    intro i hi
    have := hquarter i (by omega)
    rwa [show i + 3*2^(j+2) = i + 6*gg by omega] at this
  have he : ∀ i, i < gg → x p i = true := fun i hi => heighth i (by omega)
  -- no class rooted in (p - 2gg, p) contains the vertex p
  have hP0 : ∀ s : ℕ, 1 ≤ s → s < 2*gg → x (p - (s:ℤ)) s = true → False := by
    intro s hs1 hs2 hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank (j+2) (s+1) (by omega) (by omega)
    have hi2 := hpow2 i hi1
    have hile : 2^i ≤ 2^(j+2) := Nat.pow_le_pow_right (by norm_num) hij
    have u3 := hPgen (p - (s:ℤ)) i hi1 (by omega) s (by omega) (by omega) hx
    have hpi : x p (0 + 2^(j+4) - 2^i) = true := by
      have := hq6 (2*gg - 2^i) (by omega)
      rwa [show 2*gg - 2^i + 6*gg = 0 + 2^(j+4) - 2^i by omega] at this
    have := rt1h_own (j+4) x hexact i (by omega) (p - (s:ℤ)) p s (s + 2^(j+4) - 2^i) 0 (0 + 2^(j+4) - 2^i)
      (by omega) (by omega) rfl rfl (by omega) hx u3 (he 0 (by omega)) hpi
    omega
  have hin : ∀ (r : ℤ) (c : ℕ), 3*gg ≤ c → c < 5*gg → x r c = true →
      (∀ i < 2*gg, x r i = true) ∨
      (∀ b < 8*gg, x r b = (decide (b < gg) || (decide (3*gg ≤ b) && decide (b < 5*gg)) || decide (7*gg ≤ b))) := by
    intro r c hc1 hc2 hx
    rcases hinner r c (by omega) (by omega) hx with hF | hI
    · left; intro i hi; exact (hF i (by omega)).1
    · right; intro b hb
      have := hI b (by omega)
      rw [hg] at this; exact this
  have hin0 : ∀ (r : ℤ) (c : ℕ), 3*gg ≤ c → c < 5*gg → x r c = true → ∀ i < gg, x r i = true := by
    intro r c hc1 hc2 hx i hi
    rcases hin r c hc1 hc2 hx with hF | hI
    · exact hF i (by omega)
    · rw [hI i (by omega), decide_eq_true hi]; rfl
  have hfold' : ∀ (r : ℤ) (c : ℕ), gg ≤ c → c < 3*gg → (x r c || x r (c + 4*gg)) = true →
      (∀ i < gg, x r i = true) ∨
      (∀ b < 4*gg, (x r b || x r (b + 4*gg)) = (decide (b < hh) ||
        (decide (3*hh ≤ b) && decide (b < 5*hh)) || decide (7*hh ≤ b))) := by
    intro r c hc1 hc2 hx
    rcases hfold r c (by omega) (by omega) (by rw [e3]; exact hx) with hF | hJ
    · left; intro i hi
      have := (hF i (by omega)).1
      rw [e3] at this
      rcases Bool.or_eq_true _ _ |>.mp this with h | h
      · exact h
      · exact hin0 r (i + 4*gg) (by omega) (by omega) h i hi
    · right; intro b hb
      have := hJ b (by omega)
      rw [e3, hhh] at this; exact this
  -- a class in the fold-island case contains the vertices below hh
  have hJlow : ∀ (r : ℤ), (∀ b < 4*gg, (x r b || x r (b + 4*gg)) = (decide (b < hh) ||
        (decide (3*hh ≤ b) && decide (b < 5*hh)) || decide (7*hh ≤ b))) → ∀ s, s < hh → x r s = true := by
    intro r hJ s hs
    have := hJ s (by omega)
    rw [decide_eq_true hs] at this
    rcases Bool.or_eq_true _ _ |>.mp (by rw [this]; rfl) with h | h
    · exact h
    · exact hin0 r (s + 4*gg) (by omega) (by omega) h s (by omega)
  have hpar : x p (t+1+4*gg) = true := hP1up p (t+1) (by omega) (by omega) hxt
  obtain ⟨a', ha', hx1, hx2⟩ := hcover (4*gg+1) (by omega) (by omega) (p + (t:ℤ))
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = p + (t:ℤ) - (a':ℤ) := ⟨_, rfl⟩
  rw [← hr] at hx1 hx2
  have hx2' : x r (a'+1+4*gg) = true := by
    rwa [show a'+1+4*gg = a'+(4*gg+1) by omega]
  rcases Nat.lt_trichotomy a' t with hlt | heq | hgt
  · exfalso
    by_cases hsm : a' + 1 < 2*gg
    · have hlow := hP1dn r (a'+1) hsm hx2'
      have := rt1h_own (j+4) x hexact (j+3) (by omega) r p (a'+1) (a'+1+4*gg) (t+1) (t+1+4*gg)
        (by omega) (by omega) (by omega) (by omega) (by omega) hlow hx2' hxt hpar
      omega
    · have hx2'' : x r (a'+1-2*gg+6*gg) = true := by
        rwa [show a'+1-2*gg+6*gg = a'+(4*gg+1) by omega]
      have hlow := hP2dn r (a'+1-2*gg) (by omega) hx2''
      have hpar' : x p (t+1-2*gg+6*gg) = true := by
        rwa [show t+1-2*gg+6*gg = t+1+4*gg by omega]
      have := rt1h_own (j+4) x hexact (j+2) (by omega) r p (a'+1-2*gg) (a'+1-2*gg+6*gg) (t+1-2*gg) (t+1-2*gg+6*gg)
        (by omega) (by omega) (by omega) (by omega) (by omega) hlow hx2'' (he _ (by omega)) hpar'
      omega
  · left
    have hrp : r = p := by omega
    rw [hrp, heq] at hx1; exact hx1
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, a' = t + s := ⟨a' - t, by omega⟩
    have hrs : r = p - (s:ℤ) := by omega
    by_cases hinn : 3*gg ≤ a'
    · exfalso
      rcases hin r a' hinn (by omega) hx1 with hF | hI
      · exact hP0 s (by omega) (by omega) (by rw [← hrs]; exact hF s (by omega))
      · have hlow : x r (a'+1) = true := by
          rw [hI (a'+1) (by omega), decide_eq_true (by omega : 3*gg ≤ a'+1),
            decide_eq_true (by omega : a'+1 < 5*gg)]; simp
        have := rt1h_own (j+4) x hexact (j+3) (by omega) r p (a'+1) (a'+1+4*gg) (t+1) (t+1+4*gg)
          (by omega) (by omega) (by omega) (by omega) (by omega) hlow hx2' hxt hpar
        omega
    · rcases hfold' r a' (by omega) (by omega) (by rw [hx1]; rfl) with hF | hJ
      · by_cases hsg : s < gg
        · exact (hP0 s (by omega) (by omega) (by rw [← hrs]; exact hF s hsg)).elim
        · right
          have hsg' : s = gg := by omega
          have hrg : r = p - ((2^(j+1) : ℕ) : ℤ) := by rw [hg]; omega
          rw [← hrg]
          refine ⟨by omega, ?_, ?_⟩
          · rwa [show 3*2^(j+1) - 1 = a' by omega]
          · rwa [show 7*2^(j+1) = a'+(4*gg+1) by omega]
      · exfalso
        by_cases hsh : s < hh
        · exact hP0 s (by omega) (by omega) (by rw [← hrs]; exact hJlow r hJ s hsh)
        · have h1 := hJ a' (by omega)
          rw [hx1] at h1
          by_cases h5 : a' < 5*hh
          · have h2 := hJ (a'+1) (by omega)
            rw [hx2', decide_eq_false (by omega : ¬ a'+1 < hh), decide_eq_false (by omega : ¬ a'+1 < 5*hh),
              decide_eq_false (by omega : ¬ 7*hh ≤ a'+1)] at h2
            simp at h2
          · rw [decide_eq_false (by omega : ¬ a' < hh), decide_eq_false h5,
              decide_eq_false (by omega : ¬ 7*hh ≤ a')] at h1
            simp at h1
