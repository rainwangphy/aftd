import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsOuterFull

/-!
# cycle_power_dyadic_middle_offset_fold_island_third_neighbour_no_middle

Topic: combinatorics   Node: 5454679101e4

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-09); no claim about the open problem itself.

Let G = 2^(j+1), H = 2^j, D = 8G = 16H = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, H) ∪ [3H, 5H) ∪ [7H, 8H) on [0, 4G). Let the class x p have no offset in [3G, 5G) and let its fold be exactly the fold island [0, H) ∪ [3H, 5H) ∪ [7H, 8H). Then the class rooted at p + 3H has no offset in the middle half [2G, 6G). (A step towards cycle_power_dyadic_middle_offset_fold_island_impossible.)
-/

theorem cycle_power_dyadic_middle_offset_fold_island_third_neighbour_no_middle (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (hno : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false)
    (hisl : ∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
      (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ c, 2^(j+2) ≤ c → c < 3*2^(j+2) → x (p + ((3*2^j : ℕ) : ℤ)) c = false := by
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
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = p + ((3*2^j : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hR]
  have hRh : R = p + ((3*hh : ℕ) : ℤ) := by rw [hR, hhh]
  -- the class p owns the rank-(j+2) pair at p + 3hh
  have c3 : x p (3*hh) = true := by
    have := hisl (3*hh) (by omega)
    rw [e3, hhh, decide_eq_true (le_refl _), decide_eq_true (by omega : 3*hh < 5*hh)] at this
    rcases Bool.or_eq_true _ _ |>.mp (by rw [this]; simp) with h | h
    · exact h
    · exact hP1dn p (3*hh) (by omega) h
  have c15 : x p (3*hh + 6*gg) = true := by
    have := hisl (7*hh) (by omega)
    rw [e3, hhh, decide_eq_true (le_refl _)] at this
    rcases Bool.or_eq_true _ _ |>.mp (by rw [this]; simp) with h | h
    · rw [hno (7*hh) (by omega) (by omega)] at h; exact absurd h (by simp)
    · rwa [show 3*hh + 6*gg = 7*hh + 4*gg by omega]
  have own1 : ∀ (r : ℤ) (b : ℕ), b < 2*gg → r + (b:ℤ) = R → x r b = true → x r (b + 6*gg) = true → r = p := by
    intro r b hb hrb f1 f2
    exact rt1h_own (j+4) x hexact (j+2) (by omega) r p b (b + 6*gg) (3*hh) (3*hh + 6*gg)
      (by omega) (by omega) (by omega) (by omega) (by omega) f1 f2 c3 c15
  have hin2 : ∀ (r : ℤ) (c : ℕ), 3*gg ≤ c → c < 5*gg → x r c = true →
      (∀ i < 2*gg, x r i = true ∧ x r (i + 6*gg) = true) ∨
      (∀ b < 8*gg, x r b = (decide (b < gg) || (decide (3*gg ≤ b) && decide (b < 5*gg)) || decide (7*gg ≤ b))) := by
    intro r c hc1 hc2 hx
    rcases hinner r c (by omega) (by omega) hx with hF | hI
    · left; intro i hi
      have := hF i (by omega)
      rwa [show i + 3*2^(j+2) = i + 6*gg by omega] at this
    · right; intro b hb
      have := hI b (by omega)
      rw [hg] at this; exact this
  have hRin : ∀ c, 3*gg ≤ c → c < 5*gg → x R c = true → False := by
    intro c hc1 hc2 hx
    rcases hin2 R c hc1 hc2 hx with hF | hI
    · obtain ⟨f1, f2⟩ := hF 0 (by omega)
      have := own1 R 0 (by omega) (by omega) f1 (by rwa [Nat.zero_add] at f2 ⊢)
      omega
    · have hI0 : x R 0 = true := by
        rw [hI 0 (by omega), decide_eq_true (by omega : 0 < gg)]; rfl
      have hIhigh : ∀ b, 7*gg ≤ b → b < 8*gg → x R b = true := by
        intro b hb1 hb2
        rw [hI b hb2, decide_eq_true hb1]; simp
      obtain ⟨a', ha', hx1, hx2⟩ := hcover (13*hh) (by omega) (by omega) R
      by_cases h0 : a' = 0
      · subst h0
        have e0 : R - ((0:ℕ):ℤ) = R := by simp
        rw [e0, Nat.zero_add] at hx2
        rw [hI (13*hh) (by omega), decide_eq_false (by omega : ¬ 13*hh < gg),
          decide_eq_false (by omega : ¬ 13*hh < 5*gg), decide_eq_false (by omega : ¬ 7*gg ≤ 13*hh)] at hx2
        simp at hx2
      by_cases h1 : a' < gg
      · obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank (j+1) (a'+1) (by omega) (by omega)
        have hi2 := hpow2 i hi1
        have hile : 2^i ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hij
        have u3 := hPgen (R - (a':ℤ)) i hi1 (by omega) a' (by omega) (by omega) hx1
        have := rt1h_own (j+4) x hexact i (by omega) (R - (a':ℤ)) R a' (a' + 2^(j+4) - 2^i) 0 (0 + 2^(j+4) - 2^i)
          (by omega) (by omega) rfl rfl (by omega) hx1 u3 hI0 (hIhigh _ (by omega) (by omega))
        omega
      · have u := hP2up (R - (a':ℤ)) a' (by omega) (by omega) hx1
        have := own1 (R - (a':ℤ)) a' (by omega) (by omega) hx1 u
        omega
  have hnoR : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x R c = false := by
    intro c hc1 hc2
    by_contra hc
    exact hRin c (by omega) (by omega) (by simpa using hc)
  intro c hc1 hc2
  by_contra hcon
  have hx : x R c = true := by simpa using hcon
  by_cases hci : 3*gg ≤ c ∧ c < 5*gg
  · exact hRin c hci.1 hci.2 hx
  obtain ⟨c', hc'1, hc'2, hfc⟩ : ∃ c', gg ≤ c' ∧ c' < 3*gg ∧ (x R c' || x R (c' + 4*gg)) = true := by
    by_cases hlow : c < 3*gg
    · exact ⟨c, by omega, hlow, by rw [hx]; rfl⟩
    · exact ⟨c - 4*gg, by omega, by omega, by
        rw [show c - 4*gg + 4*gg = c by omega, hx]; simp⟩
  rcases hfold R c' (by omega) (by omega) (by rw [e3]; exact hfc) with hF | hJ
  · have hE : ∀ i < 2^(j+1), x R i = true ∧ x R (i + 7*2^(j+1)) = true := by
      intro i hi
      obtain ⟨f1, f2⟩ := hF i hi
      rw [e3] at f1 f2
      constructor
      · rcases Bool.or_eq_true _ _ |>.mp f1 with h | h
        · exact h
        · exact (hRin (i + 4*gg) (by omega) (by omega) h).elim
      · rcases Bool.or_eq_true _ _ |>.mp f2 with h | h
        · exact (hRin (i + 3*2^(j+1)) (by omega) (by omega) h).elim
        · rwa [show i + 3*2^(j+1) + 4*gg = i + 7*2^(j+1) by omega] at h
    obtain ⟨f1, f2⟩ := cycle_power_dyadic_middle_offset_outer_eighths_outer_full j x htight hexact hcover hinner hfold
      R c hc1 hc2 hx hnoR hE 0 (by omega)
    have := own1 R 0 (by omega) (by omega) f1 (by rwa [show 0 + 6*gg = 0 + 3*2^(j+2) by omega])
    omega
  · have hJ' : ∀ b < 4*gg, (x R b || x R (b + 4*gg)) = (decide (b < hh) ||
        (decide (3*hh ≤ b) && decide (b < 5*hh)) || decide (7*hh ≤ b)) := by
      intro b hb
      have := hJ b (by omega)
      rw [e3, hhh] at this; exact this
    have f1 := hJlow R hJ' 0 (by omega)
    have f2 : x R (0 + 6*gg) = true := by
      have := hJ' (4*hh) (by omega)
      rw [decide_eq_false (by omega : ¬ 4*hh < hh), decide_eq_true (by omega : 3*hh ≤ 4*hh),
        decide_eq_true (by omega : 4*hh < 5*hh)] at this
      rcases Bool.or_eq_true _ _ |>.mp (by rw [this]; simp) with h | h
      · have := hP1up R (4*hh) (by omega) (by omega) h
        rwa [show 0 + 6*gg = 4*hh + 4*gg by omega]
      · rwa [show 0 + 6*gg = 4*hh + 4*gg by omega]
    have := own1 R 0 (by omega) (by omega) f1 f2
    omega
