import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsNearQuarterStepHigh

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_twin_shift

Topic: combinatorics   Node: 54699b96b02c

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-09); no claim about the open problem itself.

Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). Let the class x p contain the whole far quarter [6G, 8G) (x p (i + 6G) = true for i < 2G) and the first eighth [0, G). Assume x p contains offset 2G and not offset 2G - 1. Then the class rooted at p - G has the same four properties: it contains the far quarter [6G, 8G), the first eighth [0, G), the offset 2G, and not the offset 2G - 1.
-/

theorem cycle_power_dyadic_middle_offset_outer_eighths_twin_shift (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (h2g : x p (2^(j+2)) = true) (hl : x p (2^(j+2) - 1) = false) :
    (∀ i < 2^(j+2), x (p - ((2^(j+1) : ℕ) : ℤ)) (i + 3*2^(j+2)) = true) ∧
    (∀ i < 2^(j+1), x (p - ((2^(j+1) : ℕ) : ℤ)) i = true) ∧
    x (p - ((2^(j+1) : ℕ) : ℤ)) (2^(j+2)) = true ∧
    x (p - ((2^(j+1) : ℕ) : ℤ)) (2^(j+2) - 1) = false := by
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
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = p - ((2^(j+1) : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hr]
  have hrg : r = p - (gg:ℤ) := by rw [hr, hg]
  have hst := cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_step_high j x htight hexact hcover
    hinner hfold p hquarter heighth (2^(j+2) - 1) (by omega) (by omega)
    (by rwa [show 2^(j+2) - 1 + 1 = 2^(j+2) by omega])
  rcases hst with h | ⟨_, h3, h7⟩
  · rw [hl] at h; exact absurd h (by simp)
  rw [← hr] at h3 h7
  have hnoin : ∀ c, 3*gg ≤ c → c < 5*gg → x r c = true → False := by
    intro c hc1 hc2 hx
    rcases hin r c hc1 hc2 hx with hF | hI
    · exact hP0 gg (by omega) (by omega) (by rw [← hrg]; exact hF gg (by omega))
    · have := hI (3*2^(j+1) - 1) (by omega)
      rw [h3, decide_eq_false (by omega : ¬ 3*2^(j+1) - 1 < gg),
        decide_eq_false (by omega : ¬ 3*gg ≤ 3*2^(j+1) - 1),
        decide_eq_false (by omega : ¬ 7*gg ≤ 3*2^(j+1) - 1)] at this
      simp at this
  have hE : ∀ i < gg, x r i = true ∧ x r (i + 7*gg) = true := by
    rcases hfold r (3*2^(j+1) - 1) (by omega) (by omega) (by rw [h3]; rfl) with hF | hJ
    · intro i hi
      obtain ⟨f1, f2⟩ := hF i (by omega)
      rw [e3] at f1 f2
      constructor
      · rcases Bool.or_eq_true _ _ |>.mp f1 with h | h
        · exact h
        · exact (hnoin (i + 4*gg) (by omega) (by omega) h).elim
      · rcases Bool.or_eq_true _ _ |>.mp f2 with h | h
        · exact (hnoin (i + 3*2^(j+1)) (by omega) (by omega) h).elim
        · rwa [show i + 3*2^(j+1) + 4*gg = i + 7*gg by omega] at h
    · exfalso
      have := hJ (3*2^(j+1) - 1) (by omega)
      rw [h3, hhh] at this
      rw [decide_eq_false (by omega : ¬ 3*2^(j+1) - 1 < hh),
        decide_eq_false (by omega : ¬ 3*2^(j+1) - 1 < 5*hh),
        decide_eq_false (by omega : ¬ 7*hh ≤ 3*2^(j+1) - 1)] at this
      simp at this
  have hE' : ∀ i < 2^(j+1), x r i = true ∧ x r (i + 7*2^(j+1)) = true := by
    intro i hi
    have := hE i (by omega)
    rw [hg]; exact this
  have hfar := cycle_power_dyadic_middle_offset_outer_eighths_far_quarter j x htight hexact hcover hinner r
    (3*2^(j+1) - 1) (by omega) (by omega) h3 hE'
  have hQ : ∀ i < 2^(j+2), x r (i + 3*2^(j+2)) = true := by
    intro i hi
    by_cases hig : i < 2^(j+1)
    · exact hfar i hig
    · have := (hE (i - gg) (by omega)).2
      rwa [show i - gg + 7*gg = i + 3*2^(j+2) by omega] at this
  have hEl : ∀ i < 2^(j+1), x r i = true := fun i hi => (hE' i hi).1
  have hdown : ∀ n, n ≤ gg - 1 → x r (3*gg - 1 - n) = true := by
    intro n
    induction n with
    | zero => intro _; rwa [show 3*gg - 1 - 0 = 3*2^(j+1) - 1 by omega]
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      rcases cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_step_high j x htight hexact hcover
        hinner hfold r hQ hEl (3*gg - 1 - (n+1)) (by omega) (by omega)
        (by rwa [show 3*gg - 1 - (n+1) + 1 = 3*gg - 1 - n by omega]) with h | ⟨h, _⟩
      · exact h
      · omega
  refine ⟨hQ, hEl, ?_, ?_⟩
  · have := hdown (gg - 1) (le_refl _)
    rwa [show 3*gg - 1 - (gg - 1) = 2^(j+2) by omega] at this
  · by_contra hc
    have hc' : x r (2*gg - 1) = true := by
      rw [show 2*gg - 1 = 2^(j+2) - 1 by omega]; simpa using hc
    have hup := hP2up r (2*gg - 1) (by omega) (by omega) hc'
    have hq1 := he (gg - 1) (by omega)
    have hq2 := hq6 (gg - 1) (by omega)
    have := rt1h_own (j+4) x hexact (j+2) (by omega) r p (2*gg - 1) (2*gg - 1 + 6*gg) (gg - 1) (gg - 1 + 6*gg)
      (by omega) (by omega) (by omega) (by omega) (by omega) hc' hup hq1 hq2
    omega
