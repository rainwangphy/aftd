import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# cycle_power_dyadic_middle_island_block_neighbourhood_three_of_outer_full

Topic: combinatorics   Node: b084a9470613

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-03); no claim about the open problem itself.

Coarse island leaf on the window of radius 3g, no vertex-count hypothesis. Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a), suppose every class that contains an offset in the middle half [D/4, 3D/4) contains both outer quarters [0, D/4) and [3D/4, D) completely or is exactly the island [0, g) ∪ [3g, 5g) ∪ [7g, D), and suppose the class rooted at p is that island. Then every root r with |r - p| ≤ 3g and g dividing r - p carries a union of whole g-blocks: x r a = x r (g·⌊a/g⌋) for every a < D.
-/

theorem rt1f_rank (j : ℕ) : ∀ n : ℕ, 2 ≤ n → n ≤ 2^j → ∃ i, 1 ≤ i ∧ i ≤ j ∧ 2^(i-1) < n ∧ n ≤ 2^i := by
  induction j with
  | zero => intro n h1 h2; simp at h2; omega
  | succ j ih =>
    intro n h1 h2
    by_cases h : n ≤ 2^j
    · obtain ⟨i, a, b, c, d⟩ := ih n h1 h
      exact ⟨i, a, by omega, c, d⟩
    · exact ⟨j+1, by omega, le_refl _, by simpa using (not_le.mp h), h2⟩

theorem rt1f_adjacent (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, 7*2^j ≤ b → s + b < 8*2^j → x (p + (s:ℤ)) b = false) ∧
    (∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, s ≤ b → b < 2^j → x (p - (s:ℤ)) b = false) ∧
    x (p + 2^j) (2^j - 1) = true ∧ x (p + 2^j) (7*2^j - 1) = true ∧
    x (p - 2^j) (2^j) = true ∧ x (p - 2^j) (7*2^j) = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hg2 : 2 ≤ 2^j := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have hA1 : ∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, 7*2^j ≤ b → s + b < 8*2^j →
      x (p + (s:ℤ)) b = false := by
    intro s hs0 hsg b hb1 hb2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1f_rank j (8*2^j - b) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hi2 : 2^i = 2 * 2^(i-1) := by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
      simp [pow_succ]; ring
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p + (s:ℤ))) (htight _)
    have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    -- offset of the parent
    set a := b + 2^i - 8*2^j with ha
    have hab : a + 2^(j+3) - 2^i = b := by omega
    have hxa : x (p + (s:ℤ)) a = true :=
      (hpar a (by omega)).1 (by omega) (by rw [hab]; exact hx)
    have e1 : p + (s:ℤ) = (p + ((s + a : ℕ):ℤ)) - (a:ℤ) := by push_cast; ring
    have e2 : p = (p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ) := by ring
    have h1 : x ((p + ((s + a : ℕ):ℤ)) - (a:ℤ)) a = true := by rw [← e1]; exact hxa
    have h2 : x ((p + ((s + a : ℕ):ℤ)) - (a:ℤ)) (a + 2^(j+3) - 2^i) = true := by
      rw [← e1, hab]; exact hx
    have h3 : x ((p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ)) (s + a) = true := by
      rw [← e2, hI _ (by omega)]; simp; left; left; omega
    have h4 : x ((p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ)) (s + a + 2^(j+3) - 2^i) = true := by
      rw [← e2, hI _ (by omega)]; simp; right; omega
    have := huniq _ a (s + a) (by omega) (by omega) h1 h2 h3 h4
    omega
  have hA3 : ∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, s ≤ b → b < 2^j → x (p - (s:ℤ)) b = false := by
    intro s hs0 hsg b hb1 hb2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1f_rank j (b + 1) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p - (s:ℤ))) (htight _)
    have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    have hxb : x (p - (s:ℤ)) (b + 2^(j+3) - 2^i) = true := (hpar b (by omega)).2 (by omega) hx
    have e1 : p - (s:ℤ) = (p + ((b - s : ℕ):ℤ)) - (b:ℤ) := by
      push_cast [Nat.cast_sub hb1]; ring
    have e2 : p = (p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ) := by ring
    have h1 : x ((p + ((b - s : ℕ):ℤ)) - (b:ℤ)) b = true := by rw [← e1]; exact hx
    have h2 : x ((p + ((b - s : ℕ):ℤ)) - (b:ℤ)) (b + 2^(j+3) - 2^i) = true := by
      rw [← e1]; exact hxb
    have h3 : x ((p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ)) (b - s) = true := by
      rw [← e2, hI _ (by omega)]; simp; left; left; omega
    have h4 : x ((p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ)) (b - s + 2^(j+3) - 2^i) = true := by
      rw [← e2, hI _ (by omega)]; simp; right; omega
    have := huniq _ b (b - s) (by omega) (by omega) h1 h2 h3 h4
    omega
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hR : x (p + 2^j) (7*2^j - 1) = true := by
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (7*2^j - 1) (by omega) (by omega) (p + 2^j)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0; simpa using ha1
    · exfalso
      by_cases hag : a = 2^j
      · subst hag
        rw [show p + (2:ℤ)^j - ((2^j : ℕ):ℤ) = p by push_cast; ring, hI _ (by omega)] at ha0
        simp at ha0
      · have := hA1 (2^j - a) (by omega) (by omega) (a + (7*2^j - 1)) (by omega) (by omega)
        rw [show p + ((2^j - a : ℕ):ℤ) = p + 2^j - (a:ℤ) by
          push_cast [Nat.cast_sub (show a ≤ 2^j by omega)]; ring] at this
        rw [this] at ha1; exact Bool.false_ne_true ha1
  have hL : x (p - 2^j) (2^j) = true := by
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (7*2^j - 1) (by omega) (by omega) p
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · exfalso; subst h0
      rw [show p - ((0:ℕ):ℤ) = p by simp, hI _ (by omega)] at ha1
      simp at ha1; omega
    · by_cases hag : a = 2^j
      · subst hag
        rw [show p - ((2^j : ℕ):ℤ) = p - (2:ℤ)^j by push_cast; ring] at ha0
        exact ha0
      · exfalso
        have := hA3 a hapos (by omega) a (le_refl _) (by omega)
        rw [this] at ha0; exact Bool.false_ne_true ha0
  refine ⟨hA1, hA3, ?_, hR, hL, ?_⟩
  · have := ((hparJ (p + 2^j)) (2^j - 1) (by omega)).1 (by omega)
    apply this
    rw [show 2^j - 1 + 2^(j+3) - 2^(j+1) = 7*2^j - 1 by omega]; exact hR
  · have := ((hparJ (p - 2^j)) (2^j) (by omega)).2 (by omega) hL
    rw [show 2^j + 2^(j+3) - 2^(j+1) = 7*2^j by omega] at this; exact this

theorem rt1f_thin (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ s : ℕ, 0 < s → s < 2^j → ∀ a : ℕ, 2*2^j ≤ a → a < 6*2^j →
      x (p + (s:ℤ)) a = false ∧ x (p - (s:ℤ)) a = false := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨hA1, hA3, -, -, -, -⟩ := rt1f_adjacent j hj x htight hexact hcover p hI
  intro s hs0 hsg a ha1 ha2
  constructor
  · by_contra hx
    rw [Bool.not_eq_false] at hx
    have hno := hA1 s hs0 hsg (7*2^j) (le_refl _) (by omega)
    rcases hF (p + (s:ℤ)) a (by omega) (by omega) hx with h | h
    · have := (h (2^j) (by omega)).2
      rw [show 2^j + 3*2^(j+1) = 7*2^j by omega, hno] at this
      exact Bool.false_ne_true this
    · have := h (7*2^j) (by omega)
      rw [hno] at this
      simp at this
  · by_contra hx
    rw [Bool.not_eq_false] at hx
    have hno := hA3 s hs0 hsg s (le_refl _) hsg
    rcases hF (p - (s:ℤ)) a (by omega) (by omega) hx with h | h
    · have := (h s (by omega)).1
      rw [hno] at this
      exact Bool.false_ne_true this
    · have := h s (by omega)
      rw [hno] at this
      simp at this
      omega

theorem rt1f_half (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ t < 2^(j-1), x (p + 2^j) (6*2^j + t) = true ∧ x (p + 2^j) t = true) ∧
    (∀ t < 2^(j-1), x (p - 2^j) (2*2^j - 1 - t) = true ∧ x (p - 2^j) (8*2^j - 1 - t) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hh : 2^j = 2 * 2^(j-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
    simp [pow_succ]; ring
  have hhpos : 0 < 2^(j-1) := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  obtain ⟨hA1, hA3, hg1, hR, hL, hL7⟩ := rt1f_adjacent j hj x htight hexact hcover p hI
  have hthin := rt1f_thin j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hparj := fun q => cycle_power_dyadic_tight_class_parent (j+3) j hj (by omega) (x q) (htight q)
  have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^j) x (hexact j (by omega))
  -- a class with a middle offset contains the outer eighths
  have hmid : ∀ (q : ℤ) (e : ℕ), 2*2^j ≤ e → e < 6*2^j → x q e = true →
      ∀ c < 2^j, x q c = true ∧ x q (c + 7*2^j) = true := by
    intro q e he1 he2 hx c hc
    rcases hF q e (by omega) (by omega) hx with h | h
    · refine ⟨(h c (by omega)).1, ?_⟩
      have := (h (c + 2^j) (by omega)).2
      rw [show c + 2^j + 3*2^(j+1) = c + 7*2^j by omega] at this; exact this
    · constructor
      · rw [h c (by omega)]; simp; left; left; omega
      · rw [h (c + 7*2^j) (by omega)]; simp
  constructor
  · intro t ht
    have key : x (p + 2^j) (6*2^j + t) = true := by
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (5*2^j + t + 1) (by omega) (by omega) (p + ((2*2^j - 1 : ℕ):ℤ))
      have hv : p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ) = p + 2^j := by omega
      rcases lt_trichotomy a (2^j - 1) with hlt | heq | hgt
      · exfalso
        -- the root p + 2g - 1 - a lies in (p + g, p + 2g - 1]
        have h7 : x (p + ((2*2^j - 1 : ℕ):ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^j) = true := by
          rw [show a + 2^(j+3) - 2^j = a + 7*2^j by omega]
          by_cases he : a + (5*2^j + t + 1) < 6*2^j
          · exact (hmid _ _ (by omega) he ha1 a (by omega)).2
          · have := ((hparj _) a (by omega)).2 (by omega) ha0
            rw [show a + 2^(j+3) - 2^j = a + 7*2^j by omega] at this; exact this
        have h3 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1) = true := by
          rw [hv]; exact hg1
        have h4 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1 + 2^(j+3) - 2^j) = true := by
          rw [hv, show 2^j - 1 + 2^(j+3) - 2^j = 2^(j+3) - 1 by omega]; exact (hend _).2
        have := huniq _ a (2^j - 1) (by omega) (by omega) ha0 h7 h3 h4
        omega
      · subst heq
        rw [hv, show 2^j - 1 + (5*2^j + t + 1) = 6*2^j + t by omega] at ha1
        exact ha1
      · exfalso
        rcases lt_trichotomy a (2*2^j - 1) with hlt2 | heq2 | hgt2
        · have hp := ((hparJ _) a (by omega)).2 (by omega) ha0
          have := hA1 (2*2^j - 1 - a) (by omega) (by omega) (a + 2^(j+3) - 2^(j+1)) (by omega) (by omega)
          rw [show p + ((2*2^j - 1 - a : ℕ):ℤ) = p + ((2*2^j - 1 : ℕ):ℤ) - (a:ℤ) by omega] at this
          rw [this] at hp; exact Bool.false_ne_true hp
        · subst heq2
          rw [show p + ((2*2^j - 1 : ℕ):ℤ) - ((2*2^j - 1 : ℕ):ℤ) = p by ring, hI _ (by omega)] at ha0
          simp at ha0; omega
        · have := (hthin (a - (2*2^j - 1)) (by omega) (by omega) a (by omega) (by omega)).2
          rw [show p - ((a - (2*2^j - 1) : ℕ):ℤ) = p + ((2*2^j - 1 : ℕ):ℤ) - (a:ℤ) by omega] at this
          rw [this] at ha0; exact Bool.false_ne_true ha0
    refine ⟨key, ?_⟩
    apply ((hparJ (p + 2^j)) t (by omega)).1 (by omega)
    rw [show t + 2^(j+3) - 2^(j+1) = 6*2^j + t by omega]; exact key
  · intro t ht
    have key : x (p - 2^j) (2*2^j - 1 - t) = true := by
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (5*2^j + t + 1) (by omega) (by omega) (p + ((2^j - 1 - t : ℕ):ℤ))
      rcases lt_trichotomy a (2^j - 1 - t) with hlt | heq | hgt
      · exfalso
        have := (hthin (2^j - 1 - t - a) (by omega) (by omega) (a + (5*2^j + t + 1)) (by omega) (by omega)).1
        rw [show p + ((2^j - 1 - t - a : ℕ):ℤ) = p + ((2^j - 1 - t : ℕ):ℤ) - (a:ℤ) by omega] at this
        rw [this] at ha1; exact Bool.false_ne_true ha1
      · exfalso
        subst heq
        rw [show p + ((2^j - 1 - t : ℕ):ℤ) - ((2^j - 1 - t : ℕ):ℤ) = p by ring, hI _ (by omega)] at ha1
        simp at ha1; omega
      · rcases lt_trichotomy a (2*2^j - 1 - t) with hlt2 | heq2 | hgt2
        · exfalso
          have hr : p + ((2^j - 1 - t : ℕ):ℤ) - (a:ℤ) = p - ((a - (2^j - 1 - t) : ℕ):ℤ) := by omega
          rw [hr] at ha1
          have hp := ((hparJ _) (a - (2^j - 1 - t)) (by omega)).1 (by omega)
            (by rw [show a - (2^j - 1 - t) + 2^(j+3) - 2^(j+1) = a + (5*2^j + t + 1) by omega]; exact ha1)
          have := hA3 (a - (2^j - 1 - t)) (by omega) (by omega) (a - (2^j - 1 - t)) (le_refl _) (by omega)
          rw [this] at hp; exact Bool.false_ne_true hp
        · subst heq2
          rw [show p + ((2^j - 1 - t : ℕ):ℤ) - ((2*2^j - 1 - t : ℕ):ℤ) = p - 2^j by omega] at ha0
          exact ha0
        · exfalso
          -- the root is p - g - u with 0 < u < g and contains 7g + u
          set u := a - (2*2^j - 1 - t) with hu
          have hr : p + ((2^j - 1 - t : ℕ):ℤ) - (a:ℤ) = p - 2^j - (u:ℤ) := by omega
          rw [hr] at ha0 ha1
          have h7 : x (p - 2^j - (u:ℤ)) (u + 2^(j+3) - 2^j) = true := by
            rw [show u + 2^(j+3) - 2^j = a + (5*2^j + t + 1) by omega]; exact ha1
          have h0 : x (p - 2^j - (u:ℤ)) u = true := by
            by_cases he : 2*2^j ≤ a
            · exact (hmid _ _ he (by omega) ha0 u (by omega)).1
            · exact ((hparj _) u (by omega)).1 (by omega) h7
          have h3 : x (p - 2^j - ((0:ℕ):ℤ)) 0 = true := by simpa using (hend (p - 2^j)).1
          have h4 : x (p - 2^j - ((0:ℕ):ℤ)) (0 + 2^(j+3) - 2^j) = true := by
            rw [show 0 + 2^(j+3) - 2^j = 7*2^j by omega]; simpa using hL7
          have := huniq _ u 0 (by omega) (by omega) h0 h7 h3 h4
          omega
    refine ⟨key, ?_⟩
    have := ((hparJ (p - 2^j)) (2*2^j - 1 - t) (by omega)).2 (by omega) key
    rw [show 2*2^j - 1 - t + 2^(j+3) - 2^(j+1) = 8*2^j - 1 - t by omega] at this; exact this

theorem rt1f_block (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ t < 2^j, x (p + 2^j) (6*2^j + t) = true ∧ x (p + 2^j) t = true) ∧
    (∀ t, 2^(j-1) ≤ t → t < 2^j → x (p + 2^j) (7*2^j + t) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hh : 2^j = 2 * 2^(j-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
    simp [pow_succ]; ring
  have hhpos : 0 < 2^(j-1) := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  obtain ⟨hA1, hA3, hg1, hR, hL, hL7⟩ := rt1f_adjacent j hj x htight hexact hcover p hI
  have hthin := rt1f_thin j hj x htight hexact hcover hF p hI
  obtain ⟨hB, -⟩ := rt1f_half j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hparj := fun q => cycle_power_dyadic_tight_class_parent (j+3) j hj (by omega) (x q) (htight q)
  have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^j) x (hexact j (by omega))
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have hmid : ∀ (q : ℤ) (e : ℕ), 2*2^j ≤ e → e < 6*2^j → x q e = true →
      ∀ c < 2^j, x q c = true ∧ x q (c + 7*2^j) = true := by
    intro q e he1 he2 hx c hc
    rcases hF q e (by omega) (by omega) hx with h | h
    · refine ⟨(h c (by omega)).1, ?_⟩
      have := (h (c + 2^j) (by omega)).2
      rw [show c + 2^j + 3*2^(j+1) = c + 7*2^j by omega] at this; exact this
    · constructor
      · rw [h c (by omega)]; simp; left; left; omega
      · rw [h (c + 7*2^j) (by omega)]; simp
  -- the middle of block 6
  have hK : x (p + 2^j) (6*2^j + 2^(j-1)) = true := by
    by_cases hj1 : 2^(j-1) = 1
    · rw [show 6*2^j + 2^(j-1) = 7*2^j - 1 by omega]; exact hR
    by_contra hne
    -- step 1: the class at p + 3g/2 contains 6g
    have hC3 : x (p + ((3*2^(j-1) : ℕ):ℤ)) (6*2^j) = true := by
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (5*2^j + 2^(j-1) + 1) (by omega) (by omega) (p + ((2*2^j - 1 : ℕ):ℤ))
      have hv : p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ) = p + 2^j := by omega
      rcases lt_trichotomy a (2^j - 1) with hlt | heq | hgt
      · by_cases ha' : a = 2^(j-1) - 1
        · subst ha'
          rw [show p + ((2*2^j - 1 : ℕ):ℤ) - ((2^(j-1) - 1 : ℕ):ℤ) = p + ((3*2^(j-1) : ℕ):ℤ) by omega,
            show 2^(j-1) - 1 + (5*2^j + 2^(j-1) + 1) = 6*2^j by omega] at ha1
          exact ha1
        · exfalso
          have h7 : x (p + ((2*2^j - 1 : ℕ):ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^j) = true := by
            rw [show a + 2^(j+3) - 2^j = a + 7*2^j by omega]
            by_cases he : a + (5*2^j + 2^(j-1) + 1) < 6*2^j
            · exact (hmid _ _ (by omega) he ha1 a (by omega)).2
            · have := ((hparj _) a (by omega)).2 (by omega) ha0
              rw [show a + 2^(j+3) - 2^j = a + 7*2^j by omega] at this; exact this
          have h3 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1) = true := by
            rw [hv]; exact hg1
          have h4 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1 + 2^(j+3) - 2^j) = true := by
            rw [hv, show 2^j - 1 + 2^(j+3) - 2^j = 2^(j+3) - 1 by omega]; exact (hend _).2
          have := huniq _ a (2^j - 1) (by omega) (by omega) ha0 h7 h3 h4
          omega
      · exfalso
        subst heq
        rw [hv, show 2^j - 1 + (5*2^j + 2^(j-1) + 1) = 6*2^j + 2^(j-1) by omega] at ha1
        exact hne ha1
      · exfalso
        rcases lt_trichotomy a (2*2^j - 1) with hlt2 | heq2 | hgt2
        · have hp := ((hparJ _) a (by omega)).2 (by omega) ha0
          have := hA1 (2*2^j - 1 - a) (by omega) (by omega) (a + 2^(j+3) - 2^(j+1)) (by omega) (by omega)
          rw [show p + ((2*2^j - 1 - a : ℕ):ℤ) = p + ((2*2^j - 1 : ℕ):ℤ) - (a:ℤ) by omega] at this
          rw [this] at hp; exact Bool.false_ne_true hp
        · subst heq2
          rw [show p + ((2*2^j - 1 : ℕ):ℤ) - ((2*2^j - 1 : ℕ):ℤ) = p by ring, hI _ (by omega)] at ha0
          simp at ha0; omega
        · have := (hthin (a - (2*2^j - 1)) (by omega) (by omega) a (by omega) (by omega)).2
          rw [show p - ((a - (2*2^j - 1) : ℕ):ℤ) = p + ((2*2^j - 1 : ℕ):ℤ) - (a:ℤ) by omega] at this
          rw [this] at ha0; exact Bool.false_ne_true ha0
    -- step 2: the pair (p + 3g/2 - 1, p + 7g + g/2) cannot be covered
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (6*2^j + 1) (by omega) (by omega) (p + ((3*2^(j-1) - 1 : ℕ):ℤ))
    have h30 : x (p + ((3*2^(j-1) : ℕ):ℤ) - ((0:ℕ):ℤ)) 0 = true := by
      simpa using (hend (p + ((3*2^(j-1) : ℕ):ℤ))).1
    have h36 : x (p + ((3*2^(j-1) : ℕ):ℤ) - ((0:ℕ):ℤ)) (0 + 2^(j+3) - 2^(j+1)) = true := by
      rw [show 0 + 2^(j+3) - 2^(j+1) = 6*2^j by omega]; simpa using hC3
    by_cases hag : 2^j ≤ a
    · -- the coverer owns the rank-(j+1) pair at p + 3g/2 - 1, which the class at p + g owns
      have hp := ((hparJ _) a (by omega)).2 hag ha0
      have hv : p + ((3*2^(j-1) - 1 : ℕ):ℤ) - ((2^(j-1) - 1 : ℕ):ℤ) = p + 2^j := by omega
      have h3 : x (p + ((3*2^(j-1) - 1 : ℕ):ℤ) - ((2^(j-1) - 1 : ℕ):ℤ)) (2^(j-1) - 1) = true := by
        rw [hv]; exact (hB (2^(j-1) - 1) (by omega)).2
      have h4 : x (p + ((3*2^(j-1) - 1 : ℕ):ℤ) - ((2^(j-1) - 1 : ℕ):ℤ)) (2^(j-1) - 1 + 2^(j+3) - 2^(j+1)) = true := by
        rw [hv, show 2^(j-1) - 1 + 2^(j+3) - 2^(j+1) = 6*2^j + (2^(j-1) - 1) by omega]
        exact (hB (2^(j-1) - 1) (by omega)).1
      have := huniqJ1 _ a (2^(j-1) - 1) (by omega) (by omega) ha0 hp h3 h4
      omega
    · by_cases hag1 : a = 2^j - 1
      · subst hag1
        have := hA1 (2^(j-1)) hhpos (by omega) (7*2^j) (le_refl _) (by omega)
        rw [show p + ((2^(j-1) : ℕ):ℤ) = p + ((3*2^(j-1) - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ) by omega] at this
        rw [show 2^j - 1 + (6*2^j + 1) = 7*2^j by omega, this] at ha1
        exact Bool.false_ne_true ha1
      · by_cases hah : a = 2^(j-1) - 1
        · subst hah
          rw [show p + ((3*2^(j-1) - 1 : ℕ):ℤ) - ((2^(j-1) - 1 : ℕ):ℤ) = p + 2^j by omega,
            show 2^(j-1) - 1 + (6*2^j + 1) = 6*2^j + 2^(j-1) by omega] at ha1
          exact hne ha1
        · -- the coverer owns the rank-(j+1) pair at p + 3g/2 with a nonzero offset
          have hr : p + ((3*2^(j-1) - 1 : ℕ):ℤ) - (a:ℤ) = p + ((3*2^(j-1) : ℕ):ℤ) - ((a + 1 : ℕ):ℤ) := by omega
          rw [hr] at ha1
          have h1 : x (p + ((3*2^(j-1) : ℕ):ℤ) - ((a + 1 : ℕ):ℤ)) (a + 1 + 2^(j+3) - 2^(j+1)) = true := by
            rw [show a + 1 + 2^(j+3) - 2^(j+1) = a + (6*2^j + 1) by omega]; exact ha1
          have h0 := ((hparJ _) (a + 1) (by omega)).1 (by omega) h1
          have := huniqJ1 _ (a + 1) 0 (by omega) (by omega) h0 h1 h30 h36
          omega
  have hK0 : x (p + 2^j) (2^(j-1)) = true := by
    apply ((hparJ (p + 2^j)) (2^(j-1)) (by omega)).1 (by omega)
    rw [show 2^(j-1) + 2^(j+3) - 2^(j+1) = 6*2^j + 2^(j-1) by omega]; exact hK
  -- the class at p + g contains D - 2^i for i < j
  have hpow : ∀ i, 1 ≤ i → i < j → x (p + 2^j) (2^(j+3) - 2^i) = true := by
    intro i hi1 hij
    have hile : 2^i ≤ 2^(j-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi2 : 2^(i+1) = 2 * 2^i := by ring
    have hipos : 0 < 2^i := by positivity
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega) (x (p + 2^j)) (htight _)
    simp only [Nat.add_sub_cancel] at hpar
    have hxi : x (p + 2^j) (2^i) = true := by
      rcases Nat.lt_or_ge (2^i) (2^(j-1)) with h | h
      · exact (hB _ h).2
      · rw [show 2^i = 2^(j-1) by omega]; exact hK0
    have := ((hpar (2^i)) (by omega)).2 (le_refl _) hxi
    rw [show 2^i + 2^(j+3) - 2^(i+1) = 2^(j+3) - 2^i by omega] at this; exact this
  have hE : ∀ t, 2^(j-1) ≤ t → t < 2^j → x (p + 2^j) (6*2^j + t) = true := by
    intro t ht1 ht2
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (6*2^j + t) (by omega) (by omega) (p + 2^j)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0; simpa using ha1
    exfalso
    rcases lt_trichotomy a (2^j) with hlt | heq | hgt
    · have hr : p + (2:ℤ)^j - (a:ℤ) = p + ((2^j - a : ℕ):ℤ) := by omega
      by_cases hat : 2^j ≤ a + t
      · have := hA1 (2^j - a) (by omega) (by omega) (a + (6*2^j + t)) (by omega) (by omega)
        rw [← hr] at this
        rw [this] at ha1; exact Bool.false_ne_true ha1
      · obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1f_rank j (a + 1) (by omega) (by omega)
        have hij' : i < j := by
          by_contra hc
          have : i = j := by omega
          subst this; omega
        have hile : 2^i ≤ 2^(j-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p + 2^j - (a:ℤ))) (htight _)
        have huniqi := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
        have hp := ((hpar a) (by omega)).2 (by omega) ha0
        have h3 : x (p + 2^j - ((0:ℕ):ℤ)) 0 = true := by simpa using (hend (p + 2^j)).1
        have h4 : x (p + 2^j - ((0:ℕ):ℤ)) (0 + 2^(j+3) - 2^i) = true := by
          rw [show 0 + 2^(j+3) - 2^i = 2^(j+3) - 2^i by omega]; simpa using hpow i hi1 hij'
        have := huniqi _ a 0 (by omega) (by omega) ha0 hp h3 h4
        omega
    · subst heq
      rw [show p + (2:ℤ)^j - ((2^j : ℕ):ℤ) = p by omega, hI _ (by omega)] at ha0
      simp at ha0
    · have hr : p + (2:ℤ)^j - (a:ℤ) = p - ((a - 2^j : ℕ):ℤ) := by omega
      rw [hr] at ha0
      have hp := ((hparJ _) a (by omega)).2 (by omega) ha0
      have h0 := ((hparj _) (a - 2^j) (by omega)).1 (by omega)
        (by rw [show a - 2^j + 2^(j+3) - 2^j = a + 2^(j+3) - 2^(j+1) by omega]; exact hp)
      have := hA3 (a - 2^j) (by omega) (by omega) (a - 2^j) (le_refl _) (by omega)
      rw [this] at h0; exact Bool.false_ne_true h0
  have h6 : ∀ t < 2^j, x (p + 2^j) (6*2^j + t) = true := by
    intro t ht
    rcases Nat.lt_or_ge t (2^(j-1)) with h | h
    · exact (hB t h).1
    · exact hE t h ht
  have h0 : ∀ t < 2^j, x (p + 2^j) t = true := by
    intro t ht
    apply ((hparJ (p + 2^j)) t (by omega)).1 (by omega)
    rw [show t + 2^(j+3) - 2^(j+1) = 6*2^j + t by omega]; exact h6 t ht
  refine ⟨fun t ht => ⟨h6 t ht, h0 t ht⟩, ?_⟩
  intro t ht1 ht2
  have := ((hparj (p + 2^j)) t ht2).2 ht1 (h0 t ht2)
  rw [show t + 2^(j+3) - 2^j = 7*2^j + t by omega] at this; exact this

theorem rt1f_outer (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ c < 2^j, x (p + 2^j) (2^j + c) = true ∧ x (p + 2^j) (7*2^j + c) = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  obtain ⟨hA1, hA3, hg1, hR, hL, hL7⟩ := rt1f_adjacent j hj x htight hexact hcover p hI
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hparJ2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [show j + 2 - 1 = j + 1 from rfl] at hparJ2
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniqJ2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  intro c hc
  have key : x (p + 2^j) (2^j + c) = true := by
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (6*2^j - 1 - c) (by omega) (by omega) (p + ((2*2^j + c : ℕ):ℤ))
    rcases lt_trichotomy a (2^j + c) with hlt | heq | hgt
    · exfalso
      by_cases hb : c + 1 ≤ a
      · -- the coverer owns the rank-(j+1) pair at p + 2g - 1, which the class at p + g owns
        have hr : p + ((2*2^j + c : ℕ):ℤ) - (a:ℤ) = p + ((2*2^j - 1 : ℕ):ℤ) - ((a - 1 - c : ℕ):ℤ) := by omega
        rw [hr] at ha1
        have h1 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((a - 1 - c : ℕ):ℤ)) (a - 1 - c + 2^(j+3) - 2^(j+1)) = true := by
          rw [show a - 1 - c + 2^(j+3) - 2^(j+1) = a + (6*2^j - 1 - c) by omega]; exact ha1
        have h0 := ((hparJ _) (a - 1 - c) (by omega)).1 (by omega) h1
        have hv : p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ) = p + 2^j := by omega
        have h3 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1) = true := by
          rw [hv]; exact hg1
        have h4 : x (p + ((2*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1 + 2^(j+3) - 2^(j+1)) = true := by
          rw [hv, show 2^j - 1 + 2^(j+3) - 2^(j+1) = 7*2^j - 1 by omega]; exact hR
        have := huniqJ1 _ (a - 1 - c) (2^j - 1) (by omega) (by omega) h0 h1 h3 h4
        omega
      · -- the coverer owns the rank-(j+2) pair at p + 4g - 1, which the island owns
        have hr : p + ((2*2^j + c : ℕ):ℤ) - (a:ℤ) =
            p + ((4*2^j - 1 : ℕ):ℤ) - ((a + 2*2^j - 1 - c : ℕ):ℤ) := by omega
        rw [hr] at ha1
        have h1 : x (p + ((4*2^j - 1 : ℕ):ℤ) - ((a + 2*2^j - 1 - c : ℕ):ℤ))
            (a + 2*2^j - 1 - c + 2^(j+3) - 2^(j+2)) = true := by
          rw [show a + 2*2^j - 1 - c + 2^(j+3) - 2^(j+2) = a + (6*2^j - 1 - c) by omega]; exact ha1
        have h0 := ((hparJ2 _) (a + 2*2^j - 1 - c) (by omega)).1 (by omega) h1
        have hv : p + ((4*2^j - 1 : ℕ):ℤ) - ((4*2^j - 1 : ℕ):ℤ) = p := by ring
        have h3 : x (p + ((4*2^j - 1 : ℕ):ℤ) - ((4*2^j - 1 : ℕ):ℤ)) (4*2^j - 1) = true := by
          rw [hv, hI _ (by omega)]; simp; left; right; omega
        have h4 : x (p + ((4*2^j - 1 : ℕ):ℤ) - ((4*2^j - 1 : ℕ):ℤ)) (4*2^j - 1 + 2^(j+3) - 2^(j+2)) = true := by
          rw [hv, hI _ (by omega)]; simp; right; omega
        have := huniqJ2 _ (a + 2*2^j - 1 - c) (4*2^j - 1) (by omega) (by omega) h0 h1 h3 h4
        omega
    · subst heq
      rw [show p + ((2*2^j + c : ℕ):ℤ) - ((2^j + c : ℕ):ℤ) = p + 2^j by omega] at ha0
      exact ha0
    · exfalso
      by_cases hae : a = 2*2^j + c
      · subst hae
        rw [show p + ((2*2^j + c : ℕ):ℤ) - ((2*2^j + c : ℕ):ℤ) = p by ring, hI _ (by omega)] at ha0
        simp at ha0; omega
      · have := hA1 (2*2^j + c - a) (by omega) (by omega) (a + (6*2^j - 1 - c)) (by omega) (by omega)
        rw [show p + ((2*2^j + c - a : ℕ):ℤ) = p + ((2*2^j + c : ℕ):ℤ) - (a:ℤ) by omega] at this
        rw [this] at ha1; exact Bool.false_ne_true ha1
  refine ⟨key, ?_⟩
  have := ((hparJ (p + 2^j)) (2^j + c) (by omega)).2 (by omega) key
  rw [show 2^j + c + 2^(j+3) - 2^(j+1) = 7*2^j + c by omega] at this; exact this

theorem rt1f_reflect (m : ℕ) (x : ℤ → ℕ → Bool) (c : ℤ)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true) :
    (∀ p, cycle_power_dyadic_class_weight m (fun a => x (c - p) (2^m - 1 - a)) =
      (Finset.range (2^m)).sum (fun a => (x (c - p) (2^m - 1 - a)).toNat)) ∧
    (∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (c - (v-(a : ℤ))) (2^m - 1 - a) && x (c - (v-(a : ℤ))) (2^m - 1 - (a+2^m-2^i))).toNat) = 1) ∧
    (∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (c - (v-(a : ℤ))) (2^m - 1 - a) = true ∧
        x (c - (v-(a : ℤ))) (2^m - 1 - (a+d)) = true) := by
  have hmpos : 0 < 2^m := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [Finset.sum_range_reflect (fun a => (x (c - p) a).toNat) (2^m), ← htight (c - p)]
    unfold cycle_power_dyadic_class_weight
    congr 1
    · beta_reduce
      rw [show 2^m - 1 - 0 = 2^m - 1 by omega, show 2^m - 1 - (2^m - 1) = 0 by omega, Bool.and_comm]
    · apply Finset.sum_congr rfl
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hle : 2^i ≤ 2^m := Nat.pow_le_pow_right (by norm_num) him.le
      by_cases h0 : i = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0]
        rw [← Finset.sum_range_reflect (fun a => (x (c - p) a && x (c - p) (a + 2^m - 2^i)).toNat) (2^i)]
        apply Finset.sum_congr rfl
        intro a ha
        have hai : a < 2^i := Finset.mem_range.mp ha
        beta_reduce
        rw [show 2^m - 1 - (a + 2^m - 2^i) = 2^i - 1 - a by omega,
          show 2^i - 1 - a + 2^m - 2^i = 2^m - 1 - a by omega, Bool.and_comm]
  · intro i hi v
    have hle : 2^i ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hi.le
    have hipos : 0 < 2^i := by positivity
    refine Eq.trans ?_ (hexact i hi (c - v + ((2^i - 1 : ℕ):ℤ)))
    rw [← Finset.sum_range_reflect (fun a => (x (c - v + ((2^i - 1 : ℕ):ℤ) - (a:ℤ)) a &&
        x (c - v + ((2^i - 1 : ℕ):ℤ) - (a:ℤ)) (a + 2^m - 2^i)).toNat) (2^i)]
    apply Finset.sum_congr rfl
    intro a ha
    have hai : a < 2^i := Finset.mem_range.mp ha
    rw [show c - v + ((2^i - 1 : ℕ):ℤ) - ((2^i - 1 - a : ℕ):ℤ) = c - (v - (a:ℤ)) by omega,
      show 2^m - 1 - (a + 2^m - 2^i) = 2^i - 1 - a by omega,
      show 2^i - 1 - a + 2^m - 2^i = 2^m - 1 - a by omega, Bool.and_comm]
  · intro d hd1 hd2 v
    obtain ⟨a, ha, h0, h1⟩ := hcover d hd1 hd2 (c - v + ((2^m - 1 - d : ℕ):ℤ))
    refine ⟨2^m - 1 - d - a, by omega, ?_, ?_⟩
    · rw [show c - (v - ((2^m - 1 - d - a : ℕ):ℤ)) = c - v + ((2^m - 1 - d : ℕ):ℤ) - (a:ℤ) by omega,
        show 2^m - 1 - (2^m - 1 - d - a) = a + d by omega]
      exact h1
    · rw [show c - (v - ((2^m - 1 - d - a : ℕ):ℤ)) = c - v + ((2^m - 1 - d : ℕ):ℤ) - (a:ℤ) by omega,
        show 2^m - 1 - (2^m - 1 - d - a + d) = a by omega]
      exact h0

theorem rt1f_reflect_island (j : ℕ) (x : ℤ → ℕ → Bool) (c : ℤ)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))) :
    (∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x (c - p) (2^(j+3) - 1 - a) = true →
      (∀ i < 2^(j+1), x (c - p) (2^(j+3) - 1 - i) = true ∧ x (c - p) (2^(j+3) - 1 - (i + 3*2^(j+1))) = true) ∨
      (∀ b < 2^(j+3), x (c - p) (2^(j+3) - 1 - b) =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))) ∧
    (∀ p : ℤ, (∀ b < 2^(j+3), x p b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      ∀ b < 2^(j+3), x p (2^(j+3) - 1 - b) =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hsym : ∀ p : ℤ, (∀ b < 2^(j+3), x p b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      ∀ b < 2^(j+3), x p (2^(j+3) - 1 - b) =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    intro p h b hb
    rw [h (2^(j+3) - 1 - b) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨?_, hsym⟩
  intro p a ha1 ha2 hx
  rcases hF (c - p) (2^(j+3) - 1 - a) (by omega) (by omega) hx with h | h
  · left
    intro i hi
    constructor
    · have := (h (2^(j+1) - 1 - i) (by omega)).2
      rw [show 2^(j+1) - 1 - i + 3*2^(j+1) = 2^(j+3) - 1 - i by omega] at this; exact this
    · have := (h (2^(j+1) - 1 - i) (by omega)).1
      rw [show 2^(j+3) - 1 - (i + 3*2^(j+1)) = 2^(j+1) - 1 - i by omega]; exact this
  · right
    exact hsym (c - p) h

theorem rt1f_block_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ t < 2^j, x (p - 2^j) (2*2^j - 1 - t) = true ∧ x (p - 2^j) (8*2^j - 1 - t) = true) ∧
    (∀ t, 2^(j-1) ≤ t → t < 2^j → x (p - 2^j) (2^j - 1 - t) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e1 : 2*p - (p + 2^j) = p - 2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2⟩ := rt1f_block j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_⟩
  · have h := h1 t ht
    simp only [e1] at h
    rw [show 2^(j+3) - 1 - (6*2^j + t) = 2*2^j - 1 - t by omega,
      show 2^(j+3) - 1 - t = 8*2^j - 1 - t by omega] at h
    exact h
  · have h := h2 t ht1 ht2
    simp only [e1] at h
    rw [show 2^(j+3) - 1 - (7*2^j + t) = 2^j - 1 - t by omega] at h
    exact h

theorem rt1f_t2 (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ a < 2^(j+3), (a < 2*2^j ∨ 6*2^j ≤ a) → x (p + 2^j) a = true ∧ x (p - 2^j) a = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨c1, -⟩ := rt1f_block j hj x htight hexact hcover hF p hI
  obtain ⟨l1, -⟩ := rt1f_block_left j hj x htight hexact hcover hF p hI
  have o := rt1f_outer j hj x htight hexact hcover p hI
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨-, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e1 : 2*p - (p + 2^j) = p - 2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  have ol := rt1f_outer j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 p hI'
  intro a ha hor
  constructor
  · by_cases h1 : a < 2^j
    · exact (c1 a h1).2
    by_cases h2 : a < 2*2^j
    · have h := (o (a - 2^j) (by omega)).1
      rw [show 2^j + (a - 2^j) = a by omega] at h; exact h
    by_cases h3 : a < 7*2^j
    · have h := (c1 (a - 6*2^j) (by omega)).1
      rw [show 6*2^j + (a - 6*2^j) = a by omega] at h; exact h
    · have h := (o (a - 7*2^j) (by omega)).2
      rw [show 7*2^j + (a - 7*2^j) = a by omega] at h; exact h
  · by_cases h1 : a < 2^j
    · have h := (ol (2^j - 1 - a) (by omega)).2
      simp only [e1] at h
      rw [show 2^(j+3) - 1 - (7*2^j + (2^j - 1 - a)) = a by omega] at h; exact h
    by_cases h2 : a < 2*2^j
    · have h := (l1 (2*2^j - 1 - a) (by omega)).1
      rw [show 2*2^j - 1 - (2*2^j - 1 - a) = a by omega] at h; exact h
    by_cases h3 : a < 7*2^j
    · have h := (ol (7*2^j - 1 - a) (by omega)).1
      simp only [e1] at h
      rw [show 2^(j+3) - 1 - (2^j + (7*2^j - 1 - a)) = a by omega] at h; exact h
    · have h := (l1 (8*2^j - 1 - a) (by omega)).2
      rw [show 8*2^j - 1 - (8*2^j - 1 - a) = a by omega] at h; exact h

theorem rt1f_two (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ c < 2^j, x (p + 2*2^j) (2^j + c) = false ∧ x (p + 2*2^j) (6*2^j + c) = false) ∧
    ¬ (∀ i < 2*2^j, x (p + 2*2^j) i = true ∧ x (p + 2*2^j) (i + 6*2^j) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  have hthin := rt1f_thin j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hparJ2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [show j + 2 - 1 = j + 1 from rfl] at hparJ2
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniqJ2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  -- the class at p + g owns the rank-(j+1) pairs with left end in [p + g, p + 3g)
  have hown6 : ∀ (a a' : ℕ) (q : ℤ), a < 2*2^j → a' < 2*2^j → q + (a:ℤ) = p + 2^j + (a':ℤ) →
      x q a = true → x q (a + 6*2^j) = true → a = a' := by
    intro a a' q ha ha' hq hx0 hx1
    have h1 : x (q + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (q + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+1)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega]; exact hx1
    have hv : q + (a:ℤ) - (a':ℤ) = p + 2^j := by omega
    have h3 : x (q + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact (hT a' (by omega) (by omega)).1
    have h4 : x (q + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+1)) = true := by
      rw [hv]; exact (hT _ (by omega) (by omega)).1
    exact huniqJ1 _ a a' (by omega) (by omega) h1 h2 h3 h4
  -- the island owns the rank-(j+2) pairs with left end in [p, p + g) and [p + 3g, p + 4g)
  have hown4 : ∀ (a a' : ℕ) (q : ℤ), a < 4*2^j → a' < 4*2^j → (a' < 2^j ∨ 3*2^j ≤ a') →
      q + (a:ℤ) = p + (a':ℤ) → x q a = true → x q (a + 4*2^j) = true → a = a' := by
    intro a a' q ha ha' hor hq hx0 hx1
    have h1 : x (q + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (q + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+2)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+2) = a + 4*2^j by omega]; exact hx1
    have hv : q + (a:ℤ) - (a':ℤ) = p := by omega
    have h3 : x (q + (a:ℤ) - (a':ℤ)) a' = true := by
      rw [hv, hI _ (by omega)]; simp; omega
    have h4 : x (q + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+2)) = true := by
      rw [hv, hI _ (by omega)]; simp; omega
    exact huniqJ2 _ a a' (by omega) (by omega) h1 h2 h3 h4
  refine ⟨fun c hc => ⟨?_, ?_⟩, ?_⟩
  · -- block 1
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hx7 : x (p + 2*2^j) (2^j + c + 2^(j+3) - 2^(j+1)) = true :=
      ((hparJ _) (2^j + c) (by omega)).2 (by omega) hx
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (5*2^j - c) (by omega) (by omega) (p + ((3*2^j + c : ℕ):ℤ))
    by_cases h1 : 2*2^j + c < a
    · have := (hthin (3*2^j + c - a) (by omega) (by omega) a (by omega) (by omega)).1
      rw [show p + ((3*2^j + c - a : ℕ):ℤ) = p + ((3*2^j + c : ℕ):ℤ) - (a:ℤ) by omega] at this
      rw [this] at ha0; exact Bool.false_ne_true ha0
    by_cases h2 : a = 2*2^j + c
    · subst h2
      have hp := ((hparJ2 _) (2*2^j + c) (by omega)).2 (by omega) ha0
      rw [show 2*2^j + c + 2^(j+3) - 2^(j+2) = 2*2^j + c + 4*2^j by omega] at hp
      have := hown4 (2*2^j + c) (3*2^j + c) _ (by omega) (by omega) (by omega) (by omega) ha0 hp
      omega
    by_cases h3 : 2^j + c < a
    · have h1' : x (p + ((3*2^j + c : ℕ):ℤ) - (a:ℤ)) (a - 2^j - c + 2^(j+3) - 2^(j+1)) = true := by
        rw [show a - 2^j - c + 2^(j+3) - 2^(j+1) = a + (5*2^j - c) by omega]; exact ha1
      have h0' := ((hparJ _) (a - 2^j - c) (by omega)).1 (by omega) h1'
      rw [show a - 2^j - c + 2^(j+3) - 2^(j+1) = a - 2^j - c + 6*2^j by omega] at h1'
      have := hown6 (a - 2^j - c) (2^j) _ (by omega) (by omega) (by omega) h0' h1'
      omega
    by_cases h4 : a = 2^j + c
    · subst h4
      rw [show p + ((3*2^j + c : ℕ):ℤ) - ((2^j + c : ℕ):ℤ) = p + 2*2^j by omega,
        show 2^j + c + (5*2^j - c) = 0 + 6*2^j by omega] at ha1
      have := hown6 0 (2^j) (p + 2*2^j) (by omega) (by omega) (by omega) (hend _).1 ha1
      omega
    · -- the coverer is rooted right of p + 2g and contains a middle offset
      rcases hF _ (a + (5*2^j - c)) (by omega) (by omega) ha1 with h | h
      · have h6 := (h a (by omega)).2
        rw [show a + 3*2^(j+1) = a + 2^(j+3) - 2^(j+1) by omega] at h6
        have hv : p + ((3*2^j + c : ℕ):ℤ) - ((2^j + c : ℕ):ℤ) = p + 2*2^j := by omega
        have h3' : x (p + ((3*2^j + c : ℕ):ℤ) - ((2^j + c : ℕ):ℤ)) (2^j + c) = true := by rw [hv]; exact hx
        have h4' : x (p + ((3*2^j + c : ℕ):ℤ) - ((2^j + c : ℕ):ℤ)) (2^j + c + 2^(j+3) - 2^(j+1)) = true := by
          rw [hv]; exact hx7
        have := huniqJ1 _ a (2^j + c) (by omega) (by omega) ha0 h6 h3' h4'
        omega
      · by_cases hb : a + (5*2^j - c) < 5*2^j
        · have e0 := h 0 (by omega)
          have e4 := h (4*2^j) (by omega)
          have e0' : x (p + ((3*2^j + c : ℕ):ℤ) - (a:ℤ)) 0 = true := by rw [e0]; simp
          have e4' : x (p + ((3*2^j + c : ℕ):ℤ) - (a:ℤ)) (0 + 4*2^j) = true := by
            rw [Nat.zero_add, e4]; simp
          have := hown4 0 (3*2^j + c - a) _ (by omega) (by omega) (by omega) (by omega) e0' e4'
          omega
        · have e := h (a + (5*2^j - c)) (by omega)
          rw [ha1] at e
          simp at e; omega
  · -- block 6
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have h0 := ((hparJ (p + 2*2^j)) c (by omega)).1 (by omega)
      (by rw [show c + 2^(j+3) - 2^(j+1) = 6*2^j + c by omega]; exact hx)
    rw [show 6*2^j + c = c + 6*2^j by omega] at hx
    have := hown6 c (2^j + c) (p + 2*2^j) (by omega) (by omega) (by push_cast; omega) h0 hx
    omega
  · intro h
    have h0 := (h 0 (by omega)).1
    have h6 := (h 0 (by omega)).2
    have := hown6 0 (2^j) (p + 2*2^j) (by omega) (by omega) (by omega) h0 h6
    omega

theorem rt1f_two_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ c < 2^j, x (p - 2*2^j) (7*2^j - 1 - c) = false ∧ x (p - 2*2^j) (2*2^j - 1 - c) = false) ∧
    ¬ (∀ i < 2*2^j, x (p - 2*2^j) i = true ∧ x (p - 2*2^j) (i + 6*2^j) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e1 : 2*p - (p + 2*2^j) = p - 2*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2⟩ := rt1f_two j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨fun c hc => ?_, fun h => h2 (fun i hi => ?_)⟩
  · have h := h1 c hc
    simp only [e1] at h
    rw [show 2^(j+3) - 1 - (2^j + c) = 7*2^j - 1 - c by omega,
      show 2^(j+3) - 1 - (6*2^j + c) = 2*2^j - 1 - c by omega] at h
    exact h
  · simp only [e1]
    have ha := h (2*2^j - 1 - i) (by omega)
    rw [show 2*2^j - 1 - i + 6*2^j = 2^(j+3) - 1 - i by omega] at ha
    rw [show 2^(j+3) - 1 - (i + 6*2^j) = 2*2^j - 1 - i by omega]
    exact ⟨ha.2, ha.1⟩

theorem rt1f_anchor (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (p : ℤ) (hq : ∀ b < 2^(j+3), (b < 2^j ∨ 7*2^j ≤ b) → x p b = true) :
    (∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, 7*2^j ≤ b → s + b < 8*2^j → x (p + (s:ℤ)) b = false) ∧
    (∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, s ≤ b → b < 2^j → x (p - (s:ℤ)) b = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hA1 : ∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, 7*2^j ≤ b → s + b < 8*2^j →
      x (p + (s:ℤ)) b = false := by
    intro s hs0 hsg b hb1 hb2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1f_rank j (8*2^j - b) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hi2 : 2^i = 2 * 2^(i-1) := by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
      simp [pow_succ]; ring
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p + (s:ℤ))) (htight _)
    have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    -- offset of the parent
    set a := b + 2^i - 8*2^j with ha
    have hab : a + 2^(j+3) - 2^i = b := by omega
    have hxa : x (p + (s:ℤ)) a = true :=
      (hpar a (by omega)).1 (by omega) (by rw [hab]; exact hx)
    have e1 : p + (s:ℤ) = (p + ((s + a : ℕ):ℤ)) - (a:ℤ) := by push_cast; ring
    have e2 : p = (p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ) := by ring
    have h1 : x ((p + ((s + a : ℕ):ℤ)) - (a:ℤ)) a = true := by rw [← e1]; exact hxa
    have h2 : x ((p + ((s + a : ℕ):ℤ)) - (a:ℤ)) (a + 2^(j+3) - 2^i) = true := by
      rw [← e1, hab]; exact hx
    have h3 : x ((p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ)) (s + a) = true := by
      rw [← e2]; exact hq _ (by omega) (Or.inl (by omega))
    have h4 : x ((p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ)) (s + a + 2^(j+3) - 2^i) = true := by
      rw [← e2]; exact hq _ (by omega) (Or.inr (by omega))
    have := huniq _ a (s + a) (by omega) (by omega) h1 h2 h3 h4
    omega
  have hA3 : ∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, s ≤ b → b < 2^j → x (p - (s:ℤ)) b = false := by
    intro s hs0 hsg b hb1 hb2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1f_rank j (b + 1) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p - (s:ℤ))) (htight _)
    have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    have hxb : x (p - (s:ℤ)) (b + 2^(j+3) - 2^i) = true := (hpar b (by omega)).2 (by omega) hx
    have e1 : p - (s:ℤ) = (p + ((b - s : ℕ):ℤ)) - (b:ℤ) := by
      push_cast [Nat.cast_sub hb1]; ring
    have e2 : p = (p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ) := by ring
    have h1 : x ((p + ((b - s : ℕ):ℤ)) - (b:ℤ)) b = true := by rw [← e1]; exact hx
    have h2 : x ((p + ((b - s : ℕ):ℤ)) - (b:ℤ)) (b + 2^(j+3) - 2^i) = true := by
      rw [← e1]; exact hxb
    have h3 : x ((p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ)) (b - s) = true := by
      rw [← e2]; exact hq _ (by omega) (Or.inl (by omega))
    have h4 : x ((p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ)) (b - s + 2^(j+3) - 2^i) = true := by
      rw [← e2]; exact hq _ (by omega) (Or.inr (by omega))
    have := huniq _ b (b - s) (by omega) (by omega) h1 h2 h3 h4
    omega
  exact ⟨hA1, hA3⟩

theorem rt1f_three (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ e < 2^j, x (p + 3*2^j) (5*2^j + e) = true) ∧
    (∀ i < 2*2^j, x (p + 3*2^j) i = true ∧ x (p + 3*2^j) (i + 6*2^j) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  have hthin := rt1f_thin j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hparJ2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [show j + 2 - 1 = j + 1 from rfl] at hparJ2
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniqJ2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  -- the class at p + g owns the rank-(j+1) pairs with left end in [p + g, p + 3g)
  have hown6 : ∀ (a a' : ℕ) (q : ℤ), a < 2*2^j → a' < 2*2^j → q + (a:ℤ) = p + 2^j + (a':ℤ) →
      x q a = true → x q (a + 6*2^j) = true → a = a' := by
    intro a a' q ha ha' hq hx0 hx1
    have h1 : x (q + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (q + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+1)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega]; exact hx1
    have hv : q + (a:ℤ) - (a':ℤ) = p + 2^j := by omega
    have h3 : x (q + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact (hT a' (by omega) (by omega)).1
    have h4 : x (q + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+1)) = true := by
      rw [hv]; exact (hT _ (by omega) (by omega)).1
    exact huniqJ1 _ a a' (by omega) (by omega) h1 h2 h3 h4
  -- the island owns the rank-(j+2) pairs with left end in [p, p + g) and [p + 3g, p + 4g)
  have hown4 : ∀ (a a' : ℕ) (q : ℤ), a < 4*2^j → a' < 4*2^j → (a' < 2^j ∨ 3*2^j ≤ a') →
      q + (a:ℤ) = p + (a':ℤ) → x q a = true → x q (a + 4*2^j) = true → a = a' := by
    intro a a' q ha ha' hor hq hx0 hx1
    have h1 : x (q + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (q + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+2)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+2) = a + 4*2^j by omega]; exact hx1
    have hv : q + (a:ℤ) - (a':ℤ) = p := by omega
    have h3 : x (q + (a:ℤ) - (a':ℤ)) a' = true := by
      rw [hv, hI _ (by omega)]; simp; omega
    have h4 : x (q + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+2)) = true := by
      rw [hv, hI _ (by omega)]; simp; omega
    exact huniqJ2 _ a a' (by omega) (by omega) h1 h2 h3 h4
  obtain ⟨hG1, -⟩ := rt1f_anchor j x htight hexact (p + 2^j)
    (fun b hb hor => (hT b hb (by omega)).1)
  obtain ⟨h2a, -⟩ := rt1f_two j hj x htight hexact hcover hF p hI
  have h5 : ∀ e < 2^j, x (p + 3*2^j) (5*2^j + e) = true := by
    intro e he
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (5*2^j + e) (by omega) (by omega) (p + 3*2^j)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0; simpa using ha1
    exfalso
    by_cases h1 : 2*2^j < a
    · have := (hthin (3*2^j - a) (by omega) (by omega) a (by omega) (by omega)).1
      rw [show p + ((3*2^j - a : ℕ):ℤ) = p + 3*2^j - (a:ℤ) by omega] at this
      rw [this] at ha0; exact Bool.false_ne_true ha0
    by_cases h2 : a = 2*2^j
    · subst h2
      rw [show p + 3*(2:ℤ)^j - ((2*2^j : ℕ):ℤ) = p + 2^j by omega] at ha0
      have hp := ((hparJ2 _) (2*2^j) (by omega)).2 (by omega) ha0
      rw [show 2*2^j + 2^(j+3) - 2^(j+2) = 2*2^j + 4*2^j by omega] at hp
      have := hown4 (2*2^j) (3*2^j) _ (by omega) (by omega) (by omega) (by omega) ha0 hp
      omega
    by_cases h3 : 2^j < a
    · by_cases hb : a + (5*2^j + e) < 7*2^j
      · have h1' : x (p + 3*2^j - (a:ℤ)) (a - 2^j + e + 2^(j+3) - 2^(j+1)) = true := by
          rw [show a - 2^j + e + 2^(j+3) - 2^(j+1) = a + (5*2^j + e) by omega]; exact ha1
        have h0' := ((hparJ _) (a - 2^j + e) (by omega)).1 (by omega) h1'
        rw [show a - 2^j + e + 2^(j+3) - 2^(j+1) = a - 2^j + e + 6*2^j by omega] at h1'
        have := hown6 (a - 2^j + e) (2^j + e) _ (by omega) (by omega) (by omega) h0' h1'
        omega
      · have := hG1 (2*2^j - a) (by omega) (by omega) (a + (5*2^j + e)) (by omega) (by omega)
        rw [show p + (2:ℤ)^j + ((2*2^j - a : ℕ):ℤ) = p + 3*2^j - (a:ℤ) by omega] at this
        rw [this] at ha1; exact Bool.false_ne_true ha1
    by_cases h4 : a = 2^j
    · subst h4
      rw [show p + 3*(2:ℤ)^j - ((2^j : ℕ):ℤ) = p + 2*2^j by omega] at ha0
      have := (h2a 0 (by omega)).1
      rw [Nat.add_zero, ha0] at this
      exact Bool.false_ne_true this.symm
    · by_cases hb : a + (5*2^j + e) < 6*2^j
      · rcases hF _ (a + (5*2^j + e)) (by omega) (by omega) ha1 with h | h
        · have h0' := (h 0 (by omega)).1
          have h6' := (h 0 (by omega)).2
          rw [show 0 + 3*2^(j+1) = 0 + 6*2^j by omega] at h6'
          have := hown6 0 (2*2^j - a) _ (by omega) (by omega) (by omega) h0' h6'
          omega
        · have ee := h (a + (5*2^j + e)) (by omega)
          rw [ha1] at ee
          simp at ee; omega
      · have h1' : x (p + 3*2^j - (a:ℤ)) (a + e - 2^j + 2^(j+3) - 2^(j+1)) = true := by
          rw [show a + e - 2^j + 2^(j+3) - 2^(j+1) = a + (5*2^j + e) by omega]; exact ha1
        have h0' := ((hparJ _) (a + e - 2^j) (by omega)).1 (by omega) h1'
        rw [show a + e - 2^j + 2^(j+3) - 2^(j+1) = a + e - 2^j + 6*2^j by omega] at h1'
        have := hown6 (a + e - 2^j) (2^j + e) _ (by omega) (by omega) (by omega) h0' h1'
        omega
  refine ⟨h5, ?_⟩
  have h50 := h5 0 (by omega)
  rcases hF (p + 3*2^j) (5*2^j + 0) (by omega) (by omega) h50 with h | h
  · intro i hi
    have := h i (by omega)
    rw [show i + 3*2^(j+1) = i + 6*2^j by omega] at this; exact this
  · exfalso
    have ee := h (5*2^j + 0) (by omega)
    rw [h50] at ee
    simp at ee

theorem rt1f_three_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ e < 2^j, x (p - 3*2^j) (3*2^j - 1 - e) = true) ∧
    (∀ i < 2*2^j, x (p - 3*2^j) i = true ∧ x (p - 3*2^j) (i + 6*2^j) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e1 : 2*p - (p + 3*2^j) = p - 3*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2⟩ := rt1f_three j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨fun e he => ?_, fun i hi => ?_⟩
  · have h := h1 e he
    simp only [e1] at h
    rw [show 2^(j+3) - 1 - (5*2^j + e) = 3*2^j - 1 - e by omega] at h
    exact h
  · have h := h2 (2*2^j - 1 - i) (by omega)
    simp only [e1] at h
    rw [show 2^(j+3) - 1 - (2*2^j - 1 - i) = i + 6*2^j by omega,
      show 2^(j+3) - 1 - (2*2^j - 1 - i + 6*2^j) = i by omega] at h
    exact ⟨h.2, h.1⟩

theorem rt1f_mop (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ c < 2*2^j, x (p + 3*2^j) (2*2^j + c) = true) ∧
    (∀ c < 2^j, x (p + 3*2^j) (4*2^j + c) = false) ∧
    (∀ c < 2*2^j, x (p + 2^j) (2*2^j + c) = false) ∧
    (∀ a, 2^j ≤ a → a < 7*2^j → x (p + 2*2^j) a = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  have hthin := rt1f_thin j hj x htight hexact hcover hF p hI
  obtain ⟨-, hA3, -, -, -, -⟩ := rt1f_adjacent j hj x htight hexact hcover p hI
  obtain ⟨h35, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  obtain ⟨hm32, hTm3⟩ := rt1f_three_left j hj x htight hexact hcover hF p hI
  obtain ⟨h2a, h2T⟩ := rt1f_two j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [show j + 2 - 1 = j + 1 from rfl] at hparJ2
  have huniqj := cycle_power_exact_pair_unique (2^(j+3)) (2^j) x (hexact j (by omega))
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniqJ2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  -- ownership helpers: a pair of rank j, j+1, j+2 has one owner
  have hownj : ∀ (q : ℤ) (a' : ℕ), a' < 2^j → x q a' = true → x q (a' + 7*2^j) = true →
      ∀ (a : ℕ) (r : ℤ), a < 2^j → r + (a:ℤ) = q + (a':ℤ) → x r a = true → x r (a + 7*2^j) = true → a = a' := by
    intro q a' ha' hq0 hq1 a r ha hr hx0 hx1
    have h1 : x (r + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (r + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^j) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^j = a + 7*2^j by omega]; exact hx1
    have hv : r + (a:ℤ) - (a':ℤ) = q := by omega
    have h3 : x (r + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact hq0
    have h4 : x (r + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^j) = true := by
      rw [hv, show a' + 2^(j+3) - 2^j = a' + 7*2^j by omega]; exact hq1
    exact huniqj _ a a' (by omega) (by omega) h1 h2 h3 h4
  have hown6 : ∀ (q : ℤ) (a' : ℕ), a' < 2*2^j → x q a' = true → x q (a' + 6*2^j) = true →
      ∀ (a : ℕ) (r : ℤ), a < 2*2^j → r + (a:ℤ) = q + (a':ℤ) → x r a = true → x r (a + 6*2^j) = true → a = a' := by
    intro q a' ha' hq0 hq1 a r ha hr hx0 hx1
    have h1 : x (r + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (r + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+1)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega]; exact hx1
    have hv : r + (a:ℤ) - (a':ℤ) = q := by omega
    have h3 : x (r + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact hq0
    have h4 : x (r + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+1)) = true := by
      rw [hv, show a' + 2^(j+3) - 2^(j+1) = a' + 6*2^j by omega]; exact hq1
    exact huniqJ1 _ a a' (by omega) (by omega) h1 h2 h3 h4
  have hown4 : ∀ (q : ℤ) (a' : ℕ), a' < 4*2^j → x q a' = true → x q (a' + 4*2^j) = true →
      ∀ (a : ℕ) (r : ℤ), a < 4*2^j → r + (a:ℤ) = q + (a':ℤ) → x r a = true → x r (a + 4*2^j) = true → a = a' := by
    intro q a' ha' hq0 hq1 a r ha hr hx0 hx1
    have h1 : x (r + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (r + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+2)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+2) = a + 4*2^j by omega]; exact hx1
    have hv : r + (a:ℤ) - (a':ℤ) = q := by omega
    have h3 : x (r + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact hq0
    have h4 : x (r + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+2)) = true := by
      rw [hv, show a' + 2^(j+3) - 2^(j+2) = a' + 4*2^j by omega]; exact hq1
    exact huniqJ2 _ a a' (by omega) (by omega) h1 h2 h3 h4
  -- island membership
  have hIt : ∀ b, b < 8*2^j → (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x p b = true := by
    intro b hb hor
    rw [hI b (by omega)]; simp; omega
  have hIf : ∀ b, b < 8*2^j → ¬ (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x p b = false := by
    intro b hb hor
    rw [hI b (by omega)]; simp; omega
  have hisl : ∀ (r : ℤ), (∀ b < 2^(j+3), x r b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      (∀ b, b < 8*2^j → (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x r b = true) ∧
      (∀ b, b < 8*2^j → ¬ (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x r b = false) := by
    intro r h
    constructor
    · intro b hb hor
      rw [h b (by omega)]; simp; omega
    · intro b hb hor
      rw [h b (by omega)]; simp; omega
  have hTp : ∀ i < 2*2^j, x (p + 2^j) i = true ∧ x (p + 2^j) (i + 6*2^j) = true :=
    fun i hi => ⟨(hT i (by omega) (by omega)).1, (hT (i + 6*2^j) (by omega) (by omega)).1⟩
  have hTm : ∀ i < 2*2^j, x (p - 2^j) i = true ∧ x (p - 2^j) (i + 6*2^j) = true :=
    fun i hi => ⟨(hT i (by omega) (by omega)).2, (hT (i + 6*2^j) (by omega) (by omega)).2⟩
  have hm3_2 : x (p - 3*2^j) (2*2^j) = true := by
    have := hm32 (2^j - 1) (by omega)
    rw [show 3*2^j - 1 - (2^j - 1) = 2*2^j by omega] at this; exact this
  -- (1) blocks 2 and 3 of the class at p + 3g
  have h1 : ∀ c < 2*2^j, x (p + 3*2^j) (2*2^j + c) = true := by
    intro c hc
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (2*2^j + c) (by omega) (by omega) (p + 3*2^j)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0; simpa using ha1
    exfalso
    have hmo : ∃ e, 2*2^j ≤ e ∧ e < 6*2^j ∧ x (p + 3*2^j - (a:ℤ)) e = true := by
      by_cases h : 2*2^j ≤ a
      · exact ⟨a, h, by omega, ha0⟩
      · exact ⟨a + (2*2^j + c), by omega, by omega, ha1⟩
    obtain ⟨e, he1, he2, hxe⟩ := hmo
    rcases hF _ e (by omega) (by omega) hxe with h | h
    · -- the coverer contains both outer quarters
      have hR : ∀ i < 2*2^j, x (p + 3*2^j - (a:ℤ)) i = true ∧ x (p + 3*2^j - (a:ℤ)) (i + 6*2^j) = true := by
        intro i hi
        have := h i (by omega)
        rw [show i + 3*2^(j+1) = i + 6*2^j by omega] at this; exact this
      by_cases c1 : a < 2*2^j
      · have := hown6 (p + 3*2^j) 0 (by omega) (hT3 0 (by omega)).1 (hT3 0 (by omega)).2 a _ c1
          (by omega) ha0 (hR a c1).2
        omega
      by_cases c2 : a = 2*2^j
      · subst c2
        have hp := ((hparJ2 _) (2*2^j) (by omega)).2 (by omega) ha0
        rw [show 2*2^j + 2^(j+3) - 2^(j+2) = 2*2^j + 4*2^j by omega] at hp
        have := hown4 p (3*2^j) (by omega) (hIt _ (by omega) (by omega))
          (hIt _ (by omega) (by omega)) (2*2^j) _ (by omega) (by omega) ha0 hp
        omega
      by_cases c3 : a < 3*2^j
      · have := (hthin (3*2^j - a) (by omega) (by omega) a (by omega) (by omega)).1
        rw [show p + ((3*2^j - a : ℕ):ℤ) = p + 3*2^j - (a:ℤ) by omega] at this
        rw [this] at ha0; exact Bool.false_ne_true ha0
      by_cases c4 : a = 3*2^j
      · subst c4
        rw [show p + 3*(2:ℤ)^j - ((3*2^j : ℕ):ℤ) = p by omega, hIf _ (by omega) (by omega)] at ha1
        exact Bool.false_ne_true ha1
      by_cases c5 : a < 4*2^j
      · have := (hthin (a - 3*2^j) (by omega) (by omega) a (by omega) (by omega)).2
        rw [show p - ((a - 3*2^j : ℕ):ℤ) = p + 3*2^j - (a:ℤ) by omega] at this
        rw [this] at ha0; exact Bool.false_ne_true ha0
      by_cases c6 : a = 4*2^j
      · subst c6
        have e0 := (hend (p + 3*2^j - ((4*2^j : ℕ):ℤ))).1
        rw [show (4*2^j : ℕ) = 0 + 4*2^j by omega] at ha0
        have := hown4 (p - 3*2^j) (2*2^j) (by omega) hm3_2 (hTm3 (2*2^j - 0 - 2*2^j + 0) (by omega) |>.2 |> fun t => by
            have := (hTm3 0 (by omega)).2
            rw [show 2*2^j + 4*2^j = 0 + 6*2^j by omega]; exact this)
          0 _ (by omega) (by push_cast; omega) e0 (by
            rw [show (0 + 4*2^j : ℕ) = 4*2^j by omega] at ha0 ⊢; exact ha0)
        omega
      · have := hown6 (p - 2^j) 0 (by omega) (hTm 0 (by omega)).1 (hTm 0 (by omega)).2 (a - 4*2^j) _
          (by omega) (by omega) (hR (a - 4*2^j) (by omega)).1 (hR (a - 4*2^j) (by omega)).2
        omega
    · -- the coverer is an island
      obtain ⟨hRt, hRf⟩ := hisl _ h
      by_cases c1 : a < 2^j
      · have := hownj (p + 3*2^j) 0 (by omega) (hT3 0 (by omega)).1
          (by have := (hT3 (2^j) (by omega)).2
              rw [show 0 + 7*2^j = 2^j + 6*2^j by omega]; exact this)
          a _ c1 (by omega) ha0 (hRt _ (by omega) (by omega))
        omega
      by_cases c2 : a < 3*2^j
      · rw [hRf a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
      by_cases c3 : a = 3*2^j
      · subst c3
        rw [show p + 3*(2:ℤ)^j - ((3*2^j : ℕ):ℤ) = p by omega, hIf _ (by omega) (by omega)] at ha1
        exact Bool.false_ne_true ha1
      by_cases c4 : a < 4*2^j
      · have h1 := hRt (a - 3*2^j) (by omega) (by omega)
        have h2 := hA3 (a - 3*2^j) (by omega) (by omega) (a - 3*2^j) (le_refl _) (by omega)
        rw [show p - ((a - 3*2^j : ℕ):ℤ) = p + 3*2^j - (a:ℤ) by omega, h1] at h2
        exact Bool.false_ne_true h2.symm
      by_cases c5 : a < 5*2^j
      · have hi := hownj (p - 2^j) 0 (by omega) (hTm 0 (by omega)).1
          (by have := (hTm (2^j) (by omega)).2
              rw [show 0 + 7*2^j = 2^j + 6*2^j by omega]; exact this)
          (a - 4*2^j) _ (by omega) (by omega) (hRt _ (by omega) (by omega)) (hRt _ (by omega) (by omega))
        have ha4 : a = 4*2^j := by omega
        subst ha4
        have hf := hRf (2^j) (by omega) (by omega)
        rw [show p + 3*(2:ℤ)^j - ((4*2^j : ℕ):ℤ) = p - 2^j by omega, (hTm (2^j) (by omega)).1] at hf
        exact Bool.false_ne_true hf.symm
      · rw [hRf a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
  refine ⟨h1, ?_, ?_, ?_⟩
  · -- (2) block 4 of p + 3g
    intro c hc
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have h0 := ((hparJ2 (p + 3*2^j)) c (by omega)).1 (by omega)
      (by rw [show c + 2^(j+3) - 2^(j+2) = 4*2^j + c by omega]; exact hx)
    rw [show 4*2^j + c = c + 4*2^j by omega] at hx
    have := hown4 p (3*2^j + c) (by omega) (hIt _ (by omega) (by omega))
      (hIt _ (by omega) (by omega)) c (p + 3*2^j) (by omega) (by push_cast; omega) h0 hx
    omega
  · -- (3) blocks 2 and 3 of p + g
    intro c hc
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hp := ((hparJ2 (p + 2^j)) (2*2^j + c) (by omega)).2 (by omega) hx
    rw [show 2*2^j + c + 2^(j+3) - 2^(j+2) = 2*2^j + c + 4*2^j by omega] at hp
    by_cases hcg : c < 2^j
    · have := hown4 p (3*2^j + c) (by omega) (hIt _ (by omega) (by omega))
        (hIt _ (by omega) (by omega)) (2*2^j + c) (p + 2^j) (by omega) (by push_cast; omega) hx hp
      omega
    · have h5 := h35 (c - 2^j) (by omega)
      rw [show 5*2^j + (c - 2^j) = c + 4*2^j by omega] at h5
      have := hown4 (p + 3*2^j) c (by omega) (hT3 c hc).1 h5 (2*2^j + c) (p + 2^j) (by omega)
        (by push_cast; omega) hx hp
      omega
  · -- (4) the class at p + 2g has nothing in blocks 1..6
    intro a ha1 ha2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    by_cases hb1 : a < 2*2^j
    · have := (h2a (a - 2^j) (by omega)).1
      rw [show 2^j + (a - 2^j) = a by omega, hx] at this
      exact Bool.false_ne_true this.symm
    by_cases hb6 : 6*2^j ≤ a
    · have := (h2a (a - 6*2^j) (by omega)).2
      rw [show 6*2^j + (a - 6*2^j) = a by omega, hx] at this
      exact Bool.false_ne_true this.symm
    rcases hF _ a (by omega) (by omega) hx with h | h
    · apply h2T
      intro i hi
      have := h i (by omega)
      rw [show i + 3*2^(j+1) = i + 6*2^j by omega] at this; exact this
    · obtain ⟨hRt, -⟩ := hisl _ h
      have := hown4 (p + 3*2^j) (2*2^j) (by omega) (by have := h1 0 (by omega); simpa using this)
        (by have := (hT3 0 (by omega)).2
            rw [show 2*2^j + 4*2^j = 0 + 6*2^j by omega]; exact this)
        (3*2^j) (p + 2*2^j) (by omega) (by push_cast; omega) (hRt _ (by omega) (by omega))
        (hRt _ (by omega) (by omega))
      omega

theorem rt1f_mop_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ c < 2*2^j, x (p - 3*2^j) (6*2^j - 1 - c) = true) ∧
    (∀ c < 2^j, x (p - 3*2^j) (4*2^j - 1 - c) = false) ∧
    (∀ c < 2*2^j, x (p - 2^j) (6*2^j - 1 - c) = false) ∧
    (∀ a, 2^j ≤ a → a < 7*2^j → x (p - 2*2^j) a = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e1 : 2*p - (p + 2^j) = p - 2^j := by ring
  have e2 : 2*p - (p + 2*2^j) = p - 2*2^j := by ring
  have e3 : 2*p - (p + 3*2^j) = p - 3*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2, h3, h4⟩ := rt1f_mop j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun a ha1 ha2 => ?_⟩
  · have h := h1 c hc
    simp only [e3] at h
    rw [show 2^(j+3) - 1 - (2*2^j + c) = 6*2^j - 1 - c by omega] at h
    exact h
  · have h := h2 c hc
    simp only [e3] at h
    rw [show 2^(j+3) - 1 - (4*2^j + c) = 4*2^j - 1 - c by omega] at h
    exact h
  · have h := h3 c hc
    simp only [e1] at h
    rw [show 2^(j+3) - 1 - (2*2^j + c) = 6*2^j - 1 - c by omega] at h
    exact h
  · have h := h4 (2^(j+3) - 1 - a) (by omega) (by omega)
    simp only [e2] at h
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - a) = a by omega] at h
    exact h

theorem rt1f_two_full (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p + 2*2^j) b = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hh : 2^j = 2 * 2^(j-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
    simp [pow_succ]; ring
  have hhpos : 0 < 2^(j-1) := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  obtain ⟨hG1, -⟩ := rt1f_anchor j x htight hexact (p + 2^j)
    (fun b hb hor => (hT b hb (by omega)).1)
  obtain ⟨-, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hparj := fun q => cycle_power_dyadic_tight_class_parent (j+3) j hj (by omega) (x q) (htight q)
  have huniqj := cycle_power_exact_pair_unique (2^(j+3)) (2^j) x (hexact j (by omega))
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  -- step A: cover (p + 3g - 1, p + 9g + e)
  have hA : ∀ e < 2^(j-1), (e = 0 ∨ x (p + 2*2^j) (2^j - 1) = true) →
      x (p + 2*2^j) (2^j - 1) = true ∧ x (p + 2*2^j) (7*2^j + e) = true := by
    intro e he hor
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (6*2^j + 1 + e) (by omega) (by omega) (p + ((3*2^j - 1 : ℕ):ℤ))
    rcases lt_trichotomy a (2^j - 1) with hlt | heq | hgt
    · exfalso
      by_cases heu : a + 1 + e < 2^j
      · -- block-6 offset: a second owner of the rank-(j+1) pair of p + 3g at p + 3g + e
        have h1' : x (p + ((3*2^j - 1 : ℕ):ℤ) - (a:ℤ)) (a + 1 + e + 2^(j+3) - 2^(j+1)) = true := by
          rw [show a + 1 + e + 2^(j+3) - 2^(j+1) = a + (6*2^j + 1 + e) by omega]; exact ha1
        have h0' := ((hparJ _) (a + 1 + e) (by omega)).1 (by omega) h1'
        have hv : p + ((3*2^j - 1 : ℕ):ℤ) - (a:ℤ) = p + 3*2^j + (e:ℤ) - ((a + 1 + e : ℕ):ℤ) := by omega
        rw [hv] at h0' h1'
        have h3 : x (p + 3*2^j + (e:ℤ) - (e:ℤ)) e = true := by
          rw [add_sub_cancel_right]; exact (hT3 e (by omega)).1
        have h4 : x (p + 3*2^j + (e:ℤ) - (e:ℤ)) (e + 2^(j+3) - 2^(j+1)) = true := by
          rw [add_sub_cancel_right, show e + 2^(j+3) - 2^(j+1) = e + 6*2^j by omega]; exact (hT3 e (by omega)).2
        have := huniqJ1 _ (a + 1 + e) e (by omega) (by omega) h0' h1' h3 h4
        omega
      · -- a ≥ g/2: a second owner of the rank-j pair of p + 2g at p + 3g - 1
        have hg1 : x (p + 2*2^j) (2^j - 1) = true := by
          rcases hor with h | h
          · omega
          · exact h
        have h7 := ((hparj _) a (by omega)).2 (by omega) ha0
        have hv : p + ((3*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ) = p + 2*2^j := by omega
        have h3 : x (p + ((3*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1) = true := by rw [hv]; exact hg1
        have h4 : x (p + ((3*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ)) (2^j - 1 + 2^(j+3) - 2^j) = true := by
          rw [hv, show 2^j - 1 + 2^(j+3) - 2^j = 2^(j+3) - 1 by omega]; exact (hend _).2
        have := huniqj _ a (2^j - 1) (by omega) (by omega) ha0 h7 h3 h4
        omega
    · subst heq
      rw [show p + ((3*2^j - 1 : ℕ):ℤ) - ((2^j - 1 : ℕ):ℤ) = p + 2*2^j by omega] at ha0 ha1
      rw [show 2^j - 1 + (6*2^j + 1 + e) = 7*2^j + e by omega] at ha1
      exact ⟨ha0, ha1⟩
    · exfalso
      have hp := ((hparJ _) a (by omega)).2 (by omega) ha0
      have := hG1 (2*2^j - 1 - a) (by omega) (by omega) (a + 2^(j+3) - 2^(j+1)) (by omega) (by omega)
      rw [show p + (2:ℤ)^j + ((2*2^j - 1 - a : ℕ):ℤ) = p + ((3*2^j - 1 : ℕ):ℤ) - (a:ℤ) by omega] at this
      rw [this] at hp; exact Bool.false_ne_true hp
  have hg1 : x (p + 2*2^j) (2^j - 1) = true := (hA 0 hhpos (Or.inl rfl)).1
  have h7lo : ∀ e < 2^(j-1), x (p + 2*2^j) (7*2^j + e) = true := fun e he => (hA e he (Or.inr hg1)).2
  have hlow : ∀ t < 2^(j-1), x (p + 2*2^j) t = true := by
    intro t ht
    apply ((hparj (p + 2*2^j)) t (by omega)).1 ht
    rw [show t + 2^(j+3) - 2^j = 7*2^j + t by omega]; exact h7lo t ht
  -- step C: cover (p + 2g + c, p + 10g - 1)
  have h0 : ∀ c < 2^j, x (p + 2*2^j) c = true := by
    intro c hc
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (8*2^j - 1 - c) (by omega) (by omega) (p + 2*2^j + (c:ℤ))
    by_cases hac : a = c
    · subst hac
      rw [add_sub_cancel_right] at ha0; exact ha0
    exfalso
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1f_rank j (c - a + 1) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hi2 : 2^i = 2 * 2^(i-1) := by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
      simp [pow_succ]; ring
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p + 2*2^j + (c:ℤ) - (a:ℤ))) (htight _)
    have huniqi := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    have h1' : x (p + 2*2^j + (c:ℤ) - (a:ℤ)) (2^i - 1 - (c - a) + 2^(j+3) - 2^i) = true := by
      rw [show 2^i - 1 - (c - a) + 2^(j+3) - 2^i = a + (8*2^j - 1 - c) by omega]; exact ha1
    have h0' := ((hpar (2^i - 1 - (c - a))) (by omega)).1 (by omega) h1'
    have hv : p + 2*2^j + (c:ℤ) - (a:ℤ) =
        p + 2*2^j + ((2^i - 1 : ℕ):ℤ) - ((2^i - 1 - (c - a) : ℕ):ℤ) := by omega
    rw [hv] at h0' h1'
    have hx2 : x (p + 2*2^j) (2^i - 1) = true := by
      by_cases hij' : i = j
      · subst hij'; exact hg1
      · have hile' : 2^i ≤ 2^(j-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact hlow _ (by omega)
    have h3 : x (p + 2*2^j + ((2^i - 1 : ℕ):ℤ) - ((2^i - 1 : ℕ):ℤ)) (2^i - 1) = true := by
      rw [add_sub_cancel_right]; exact hx2
    have h4 : x (p + 2*2^j + ((2^i - 1 : ℕ):ℤ) - ((2^i - 1 : ℕ):ℤ)) (2^i - 1 + 2^(j+3) - 2^i) = true := by
      rw [add_sub_cancel_right, show 2^i - 1 + 2^(j+3) - 2^i = 2^(j+3) - 1 by omega]; exact (hend _).2
    have := huniqi _ (2^i - 1 - (c - a)) (2^i - 1) (by omega) (by omega) h0' h1' h3 h4
    omega
  intro b hb hor
  rcases hor with h | h
  · exact h0 b h
  · by_cases hlo : b < 7*2^j + 2^(j-1)
    · have := h7lo (b - 7*2^j) (by omega)
      rw [show 7*2^j + (b - 7*2^j) = b by omega] at this; exact this
    · have := ((hparj (p + 2*2^j)) (b - 7*2^j) (by omega)).2 (by omega) (h0 _ (by omega))
      rw [show b - 7*2^j + 2^(j+3) - 2^j = b by omega] at this; exact this

theorem rt1f_two_full_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p - 2*2^j) b = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e2 : 2*p - (p + 2*2^j) = p - 2*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  have h := rt1f_two_full j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  intro b hb hor
  have hb' := h (2^(j+3) - 1 - b) (by omega) (by omega)
  simp only [e2] at hb'
  rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - b) = b by omega] at hb'
  exact hb'

theorem rt1f_free (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ c < 2*2^j, x (p - 2^j) (2*2^j + c) = !x (p + 2^j) (4*2^j + c)) ∧
    (∀ c < 2^j, x (p + 2^j) (4*2^j + c) = x (p + 2^j) (4*2^j)) ∧
    (∀ c < 2^j, x (p + 2^j) (5*2^j + c) = x (p + 2^j) (5*2^j)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  have hthin := rt1f_thin j hj x htight hexact hcover hF p hI
  obtain ⟨-, hA3, -, -, -, -⟩ := rt1f_adjacent j hj x htight hexact hcover p hI
  obtain ⟨h35, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  obtain ⟨hm32, hTm3⟩ := rt1f_three_left j hj x htight hexact hcover hF p hI
  obtain ⟨h2a, h2T⟩ := rt1f_two j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [show j + 2 - 1 = j + 1 from rfl] at hparJ2
  have huniqj := cycle_power_exact_pair_unique (2^(j+3)) (2^j) x (hexact j (by omega))
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniqJ2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  -- ownership helpers: a pair of rank j, j+1, j+2 has one owner
  have hownj : ∀ (q : ℤ) (a' : ℕ), a' < 2^j → x q a' = true → x q (a' + 7*2^j) = true →
      ∀ (a : ℕ) (r : ℤ), a < 2^j → r + (a:ℤ) = q + (a':ℤ) → x r a = true → x r (a + 7*2^j) = true → a = a' := by
    intro q a' ha' hq0 hq1 a r ha hr hx0 hx1
    have h1 : x (r + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (r + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^j) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^j = a + 7*2^j by omega]; exact hx1
    have hv : r + (a:ℤ) - (a':ℤ) = q := by omega
    have h3 : x (r + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact hq0
    have h4 : x (r + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^j) = true := by
      rw [hv, show a' + 2^(j+3) - 2^j = a' + 7*2^j by omega]; exact hq1
    exact huniqj _ a a' (by omega) (by omega) h1 h2 h3 h4
  have hown6 : ∀ (q : ℤ) (a' : ℕ), a' < 2*2^j → x q a' = true → x q (a' + 6*2^j) = true →
      ∀ (a : ℕ) (r : ℤ), a < 2*2^j → r + (a:ℤ) = q + (a':ℤ) → x r a = true → x r (a + 6*2^j) = true → a = a' := by
    intro q a' ha' hq0 hq1 a r ha hr hx0 hx1
    have h1 : x (r + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (r + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+1)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega]; exact hx1
    have hv : r + (a:ℤ) - (a':ℤ) = q := by omega
    have h3 : x (r + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact hq0
    have h4 : x (r + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+1)) = true := by
      rw [hv, show a' + 2^(j+3) - 2^(j+1) = a' + 6*2^j by omega]; exact hq1
    exact huniqJ1 _ a a' (by omega) (by omega) h1 h2 h3 h4
  have hown4 : ∀ (q : ℤ) (a' : ℕ), a' < 4*2^j → x q a' = true → x q (a' + 4*2^j) = true →
      ∀ (a : ℕ) (r : ℤ), a < 4*2^j → r + (a:ℤ) = q + (a':ℤ) → x r a = true → x r (a + 4*2^j) = true → a = a' := by
    intro q a' ha' hq0 hq1 a r ha hr hx0 hx1
    have h1 : x (r + (a:ℤ) - (a:ℤ)) a = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (r + (a:ℤ) - (a:ℤ)) (a + 2^(j+3) - 2^(j+2)) = true := by
      rw [add_sub_cancel_right, show a + 2^(j+3) - 2^(j+2) = a + 4*2^j by omega]; exact hx1
    have hv : r + (a:ℤ) - (a':ℤ) = q := by omega
    have h3 : x (r + (a:ℤ) - (a':ℤ)) a' = true := by rw [hv]; exact hq0
    have h4 : x (r + (a:ℤ) - (a':ℤ)) (a' + 2^(j+3) - 2^(j+2)) = true := by
      rw [hv, show a' + 2^(j+3) - 2^(j+2) = a' + 4*2^j by omega]; exact hq1
    exact huniqJ2 _ a a' (by omega) (by omega) h1 h2 h3 h4
  -- island membership
  have hIt : ∀ b, b < 8*2^j → (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x p b = true := by
    intro b hb hor
    rw [hI b (by omega)]; simp; omega
  have hIf : ∀ b, b < 8*2^j → ¬ (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x p b = false := by
    intro b hb hor
    rw [hI b (by omega)]; simp; omega
  have hisl : ∀ (r : ℤ), (∀ b < 2^(j+3), x r b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      (∀ b, b < 8*2^j → (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x r b = true) ∧
      (∀ b, b < 8*2^j → ¬ (b < 2^j ∨ (3*2^j ≤ b ∧ b < 5*2^j) ∨ 7*2^j ≤ b) → x r b = false) := by
    intro r h
    constructor
    · intro b hb hor
      rw [h b (by omega)]; simp; omega
    · intro b hb hor
      rw [h b (by omega)]; simp; omega
  have hTp : ∀ i < 2*2^j, x (p + 2^j) i = true ∧ x (p + 2^j) (i + 6*2^j) = true :=
    fun i hi => ⟨(hT i (by omega) (by omega)).1, (hT (i + 6*2^j) (by omega) (by omega)).1⟩
  have hTm : ∀ i < 2*2^j, x (p - 2^j) i = true ∧ x (p - 2^j) (i + 6*2^j) = true :=
    fun i hi => ⟨(hT i (by omega) (by omega)).2, (hT (i + 6*2^j) (by omega) (by omega)).2⟩
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  obtain ⟨-, -, -, hm4⟩ := rt1f_mop j hj x htight hexact hcover hF p hI
  obtain ⟨-, -, -, hm4l⟩ := rt1f_mop_left j hj x htight hexact hcover hF p hI
  have hE2 := rt1f_two_full j hj x htight hexact hcover hF p hI
  have hEm2 := rt1f_two_full_left j hj x htight hexact hcover hF p hI
  have hwin : ∀ R : ℤ, p - 3*2^j < R → R < p + 3*2^j →
      ∃ k : ℕ, 0 < k ∧ k < 6*2^j ∧ R = p - 3*2^j + (k:ℤ) := by
    intro R h1 h2
    exact ⟨(R - p + 3*2^j).toNat, by omega, by omega, by omega⟩
  -- an outer-full class rooted strictly within 3g of p is rooted at p + g or p - g
  have hT2loc : ∀ R : ℤ, p - 3*2^j < R → R < p + 3*2^j →
      (∀ i < 2*2^j, x R i = true ∧ x R (i + 6*2^j) = true) → R = p + 2^j ∨ R = p - 2^j := by
    intro R h1 h2 hR
    obtain ⟨k, hk0, hk6, rfl⟩ := hwin R h1 h2
    by_cases c1 : k < 2*2^j
    · have := hown6 (p - 3*2^j) k c1 (hTm3 k c1).1 (hTm3 k c1).2 0 _ (by omega) (by push_cast; omega)
        (hR 0 (by omega)).1 (hR 0 (by omega)).2
      omega
    by_cases c2 : k = 2*2^j
    · right; subst c2; push_cast; ring
    by_cases c3 : k < 4*2^j
    · have := hown6 (p - 2^j) (k - 2*2^j) (by omega) (hTm _ (by omega)).1 (hTm _ (by omega)).2 0 _ (by omega)
        (by push_cast; omega) (hR 0 (by omega)).1 (hR 0 (by omega)).2
      omega
    by_cases c4 : k = 4*2^j
    · left; subst c4; push_cast; ring
    · have := hown6 (p + 2^j) (k - 4*2^j) (by omega) (hTp _ (by omega)).1 (hTp _ (by omega)).2 0 _ (by omega)
        (by push_cast; omega) (hR 0 (by omega)).1 (hR 0 (by omega)).2
      omega
  -- there is no island rooted strictly within 3g of p other than p
  have hnoisl : ∀ R : ℤ, p - 3*2^j < R → R < p + 3*2^j → R ≠ p →
      ¬ (∀ b < 2^(j+3), x R b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) := by
    intro R h1 h2 hne h
    obtain ⟨hRt, hRf⟩ := hisl _ h
    obtain ⟨k, hk0, hk6, rfl⟩ := hwin R h1 h2
    have hR0 := hRt 0 (by omega) (by omega)
    have hR7 := hRt (0 + 7*2^j) (by omega) (by omega)
    by_cases c1 : k < 2^j
    · have := hownj (p - 3*2^j) k c1 (hTm3 k (by omega)).1
        (by have := (hTm3 (k + 2^j) (by omega)).2
            rw [show k + 7*2^j = k + 2^j + 6*2^j by omega]; exact this)
        0 _ (by omega) (by push_cast; omega) hR0 hR7
      omega
    by_cases c2 : k < 2*2^j
    · have := hownj (p - 2*2^j) (k - 2^j) (by omega) (hEm2 _ (by omega) (by omega)) (hEm2 _ (by omega) (by omega))
        0 _ (by omega) (by push_cast; omega) hR0 hR7
      have hk : k = 2^j := by omega
      subst hk
      have e1 := hRt (3*2^j) (by omega) (by omega)
      have e2 := hm4l (3*2^j) (by omega) (by omega)
      rw [show p - 3*(2:ℤ)^j + ((2^j : ℕ):ℤ) = p - 2*2^j by omega, e2] at e1
      exact Bool.false_ne_true e1
    by_cases c3 : k < 3*2^j
    · have := hownj (p - 2^j) (k - 2*2^j) (by omega) (hTm _ (by omega)).1
        (by have := (hTm (k - 2*2^j + 2^j) (by omega)).2
            rw [show k - 2*2^j + 7*2^j = k - 2*2^j + 2^j + 6*2^j by omega]; exact this)
        0 _ (by omega) (by push_cast; omega) hR0 hR7
      have hk : k = 2*2^j := by omega
      subst hk
      have e1 := hRf (2^j) (by omega) (by omega)
      rw [show p - 3*(2:ℤ)^j + ((2*2^j : ℕ):ℤ) = p - 2^j by omega, (hTm (2^j) (by omega)).1] at e1
      exact Bool.false_ne_true e1.symm
    by_cases c4 : k < 4*2^j
    · have := hownj p (k - 3*2^j) (by omega) (hIt _ (by omega) (by omega)) (hIt _ (by omega) (by omega))
        0 _ (by omega) (by push_cast; omega) hR0 hR7
      apply hne
      have hk : k = 3*2^j := by omega
      subst hk; push_cast; ring
    by_cases c5 : k < 5*2^j
    · have := hownj (p + 2^j) (k - 4*2^j) (by omega) (hTp _ (by omega)).1
        (by have := (hTp (k - 4*2^j + 2^j) (by omega)).2
            rw [show k - 4*2^j + 7*2^j = k - 4*2^j + 2^j + 6*2^j by omega]; exact this)
        0 _ (by omega) (by push_cast; omega) hR0 hR7
      have hk : k = 4*2^j := by omega
      subst hk
      have e1 := hRf (2^j) (by omega) (by omega)
      rw [show p - 3*(2:ℤ)^j + ((4*2^j : ℕ):ℤ) = p + 2^j by omega, (hTp (2^j) (by omega)).1] at e1
      exact Bool.false_ne_true e1.symm
    · have := hownj (p + 2*2^j) (k - 5*2^j) (by omega) (hE2 _ (by omega) (by omega)) (hE2 _ (by omega) (by omega))
        0 _ (by omega) (by push_cast; omega) hR0 hR7
      have hk : k = 5*2^j := by omega
      subst hk
      have e1 := hRt (3*2^j) (by omega) (by omega)
      have e2 := hm4 (3*2^j) (by omega) (by omega)
      rw [show p - 3*(2:ℤ)^j + ((5*2^j : ℕ):ℤ) = p + 2*2^j by omega, e2] at e1
      exact Bool.false_ne_true e1
  -- a class with a middle offset rooted strictly within 3g of p, other than p, is rooted at p + g or p - g
  have hloc : ∀ (R : ℤ) (e : ℕ), p - 3*2^j < R → R < p + 3*2^j → R ≠ p → 2*2^j ≤ e → e < 6*2^j →
      x R e = true → R = p + 2^j ∨ R = p - 2^j := by
    intro R e h1 h2 hne he1 he2 hx
    rcases hF R e (by omega) (by omega) hx with h | h
    · apply hT2loc R h1 h2
      intro i hi
      have := h i (by omega)
      rw [show i + 3*2^(j+1) = i + 6*2^j by omega] at this; exact this
    · exact absurd h (hnoisl R h1 h2 hne)
  -- (a) the rank-(j+2) pair with left end p + g + c is owned by exactly one of p + g and p - g
  have hown : ∀ c < 2*2^j, x (p - 2^j) (2*2^j + c) = !x (p + 2^j) (4*2^j + c) := by
    intro c hc
    have hnot : ¬ (x (p - 2^j) (2*2^j + c) = true ∧ x (p + 2^j) (4*2^j + c) = true) := by
      rintro ⟨hb, ha⟩
      have hbp := ((hparJ2 (p - 2^j)) (2*2^j + c) (by omega)).2 (by omega) hb
      rw [show 2*2^j + c + 2^(j+3) - 2^(j+2) = 2*2^j + c + 4*2^j by omega] at hbp
      rw [show 4*2^j + c = c + 4*2^j by omega] at ha
      have := hown4 (p + 2^j) c (by omega) (hTp c hc).1 ha (2*2^j + c) (p - 2^j) (by omega)
        (by push_cast; omega) hb hbp
      omega
    have hex : x (p - 2^j) (2*2^j + c) = true ∨ x (p + 2^j) (4*2^j + c) = true := by
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j) (by omega) (by omega) (p + 2^j + (c:ℤ))
      by_cases hRp : p + 2^j + (c:ℤ) - (a:ℤ) = p
      · exfalso
        rw [hRp, hIf a (by omega) (by omega)] at ha0
        exact Bool.false_ne_true ha0
      have hmo : ∃ e, 2*2^j ≤ e ∧ e < 6*2^j ∧ x (p + 2^j + (c:ℤ) - (a:ℤ)) e = true := by
        by_cases h : 2*2^j ≤ a
        · exact ⟨a, h, by omega, ha0⟩
        · exact ⟨a + 4*2^j, by omega, by omega, ha1⟩
      obtain ⟨e, he1, he2, hxe⟩ := hmo
      rcases hloc _ e (by omega) (by omega) hRp he1 he2 hxe with h | h
      · right
        have hac : a = c := by omega
        subst hac
        rw [h] at ha1
        rw [show 4*2^j + a = a + 4*2^j by omega]; exact ha1
      · left
        have hac : a = 2*2^j + c := by omega
        subst hac
        rw [h] at ha0; exact ha0
    rcases hex with hb | ha
    · have ha' : x (p + 2^j) (4*2^j + c) = false := by
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hnot ⟨hb, h⟩
      rw [hb, ha']; rfl
    · have hb' : x (p - 2^j) (2*2^j + c) = false := by
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hnot ⟨h, ha⟩
      rw [hb', ha]; rfl
  -- (b) uniformity inside a g-block
  have hmono : ∀ c c', c < c' → c' < 2*2^j → c' - c < 2^j →
      x (p + 2^j) (4*2^j + c) = x (p + 2^j) (4*2^j + c') := by
    intro c c' hcc hc' hd
    by_contra hneq
    cases hA : x (p + 2^j) (4*2^j + c) with
    | true =>
      have hA' : x (p + 2^j) (4*2^j + c') = false := by
        cases h : x (p + 2^j) (4*2^j + c') with
        | true => rw [hA, h] at hneq; exact absurd rfl hneq
        | false => rfl
      have hBc : x (p - 2^j) (2*2^j + c) = false := by rw [hown c (by omega), hA]; rfl
      -- cover (p + g + c, p + 5g + c')
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j + (c' - c)) (by omega) (by omega) (p + 2^j + (c:ℤ))
      by_cases hRp : p + 2^j + (c:ℤ) - (a:ℤ) = p
      · rw [hRp, hIf a (by omega) (by omega)] at ha0
        exact Bool.false_ne_true ha0
      by_cases hthinc : 2*2^j ≤ a + (c' - c) ∧ a < 2*2^j
      · -- block-6 offset: its parent gives a rank-(j+1) pair of p - g
        have h1' : x (p + 2^j + (c:ℤ) - (a:ℤ)) (a + (c' - c) - 2*2^j + 2^(j+3) - 2^(j+1)) = true := by
          rw [show a + (c' - c) - 2*2^j + 2^(j+3) - 2^(j+1) = a + (4*2^j + (c' - c)) by omega]; exact ha1
        have h0' := ((hparJ _) (a + (c' - c) - 2*2^j) (by omega)).1 (by omega) h1'
        rw [show a + (c' - c) - 2*2^j + 2^(j+3) - 2^(j+1) = a + (c' - c) - 2*2^j + 6*2^j by omega] at h1'
        have := hown6 (p - 2^j) c' hc' (hTm c' hc').1 (hTm c' hc').2 (a + (c' - c) - 2*2^j) _ (by omega)
          (by push_cast [Nat.cast_sub hcc.le, Nat.cast_sub (show 2*2^j ≤ a + (c' - c) from hthinc.1)]; omega) h0' h1'
        omega
      have hmo : ∃ e, 2*2^j ≤ e ∧ e < 6*2^j ∧ x (p + 2^j + (c:ℤ) - (a:ℤ)) e = true := by
        by_cases h : 2*2^j ≤ a
        · exact ⟨a, h, by omega, ha0⟩
        · exact ⟨a + (4*2^j + (c' - c)), by omega, by omega, ha1⟩
      obtain ⟨e, he1, he2, hxe⟩ := hmo
      rcases hloc _ e (by omega) (by omega) hRp he1 he2 hxe with h | h
      · have hac : a = c := by omega
        subst hac
        rw [h, show a + (4*2^j + (c' - a)) = 4*2^j + c' by omega, hA'] at ha1
        exact Bool.false_ne_true ha1
      · have hac : a = 2*2^j + c := by omega
        subst hac
        rw [h, hBc] at ha0
        exact Bool.false_ne_true ha0
    | false =>
      have hA' : x (p + 2^j) (4*2^j + c') = true := by
        cases h : x (p + 2^j) (4*2^j + c') with
        | true => rfl
        | false => rw [hA, h] at hneq; exact absurd rfl hneq
      have hBc' : x (p - 2^j) (2*2^j + c') = false := by rw [hown c' hc', hA']; rfl
      -- cover (p + g + c', p + 5g + c)
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j - (c' - c)) (by omega) (by omega) (p + 2^j + (c':ℤ))
      by_cases hRp : p + 2^j + (c':ℤ) - (a:ℤ) = p
      · rw [hRp, hIf a (by omega) (by omega)] at ha0
        exact Bool.false_ne_true ha0
      have hmo : ∃ e, 2*2^j ≤ e ∧ e < 6*2^j ∧ x (p + 2^j + (c':ℤ) - (a:ℤ)) e = true := by
        by_cases h : 2*2^j ≤ a
        · exact ⟨a, h, by omega, ha0⟩
        · exact ⟨a + (4*2^j - (c' - c)), by omega, by omega, ha1⟩
      obtain ⟨e, he1, he2, hxe⟩ := hmo
      rcases hloc _ e (by omega) (by omega) hRp he1 he2 hxe with h | h
      · have hac : a = c' := by omega
        subst hac
        rw [h, show a + (4*2^j - (a - c)) = 4*2^j + c by omega, hA] at ha1
        exact Bool.false_ne_true ha1
      · have hac : a = 2*2^j + c' := by omega
        subst hac
        rw [h, hBc'] at ha0
        exact Bool.false_ne_true ha0
  refine ⟨hown, fun c hc => ?_, fun c hc => ?_⟩
  · rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0; rfl
    · exact (hmono 0 c hpos (by omega) (by omega)).symm
  · rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0; rfl
    · have := hmono (2^j) (2^j + c) (by omega) (by omega) (by omega)
      rw [show 4*2^j + 2^j = 5*2^j by omega, show 4*2^j + (2^j + c) = 5*2^j + c by omega] at this
      exact this.symm

theorem cycle_power_dyadic_middle_island_block_neighbourhood_three_of_outer_full (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    ∀ r : ℤ, p - 3*2^j ≤ r → r ≤ p + 3*2^j → (r - p) % 2^j = 0 →
      ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  obtain ⟨h35, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  obtain ⟨hm32, hTm3⟩ := rt1f_three_left j hj x htight hexact hcover hF p hI
  obtain ⟨m1, m2, m3, m4⟩ := rt1f_mop j hj x htight hexact hcover hF p hI
  obtain ⟨l1, l2, l3, l4⟩ := rt1f_mop_left j hj x htight hexact hcover hF p hI
  have hE2 := rt1f_two_full j hj x htight hexact hcover hF p hI
  have hEm2 := rt1f_two_full_left j hj x htight hexact hcover hF p hI
  obtain ⟨f1, f2, f3⟩ := rt1f_free j hj x htight hexact hcover hF p hI
  -- values of the determined classes
  have v3 : ∀ a < 8*2^j, x (p + 3*2^j) a = decide (a < 4*2^j ∨ 5*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2*2^j
    · rw [(hT3 a c1).1]; symm; simp; omega
    by_cases c2 : a < 4*2^j
    · have := m1 (a - 2*2^j) (by omega)
      rw [show 2*2^j + (a - 2*2^j) = a by omega] at this
      rw [this]; symm; simp; omega
    by_cases c3 : a < 5*2^j
    · have := m2 (a - 4*2^j) (by omega)
      rw [show 4*2^j + (a - 4*2^j) = a by omega] at this
      rw [this]; symm; simp; omega
    by_cases c4 : a < 6*2^j
    · have := h35 (a - 5*2^j) (by omega)
      rw [show 5*2^j + (a - 5*2^j) = a by omega] at this
      rw [this]; symm; simp; omega
    · have := (hT3 (a - 6*2^j) (by omega)).2
      rw [show a - 6*2^j + 6*2^j = a by omega] at this
      rw [this]; symm; simp; omega
  have vm3 : ∀ a < 8*2^j, x (p - 3*2^j) a = decide (a < 3*2^j ∨ 4*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2*2^j
    · rw [(hTm3 a c1).1]; symm; simp; omega
    by_cases c2 : a < 3*2^j
    · have := hm32 (3*2^j - 1 - a) (by omega)
      rw [show 3*2^j - 1 - (3*2^j - 1 - a) = a by omega] at this
      rw [this]; symm; simp; omega
    by_cases c3 : a < 4*2^j
    · have := l2 (4*2^j - 1 - a) (by omega)
      rw [show 4*2^j - 1 - (4*2^j - 1 - a) = a by omega] at this
      rw [this]; symm; simp; omega
    by_cases c4 : a < 6*2^j
    · have := l1 (6*2^j - 1 - a) (by omega)
      rw [show 6*2^j - 1 - (6*2^j - 1 - a) = a by omega] at this
      rw [this]; symm; simp; omega
    · have := (hTm3 (a - 6*2^j) (by omega)).2
      rw [show a - 6*2^j + 6*2^j = a by omega] at this
      rw [this]; symm; simp; omega
  have v2 : ∀ a < 8*2^j, x (p + 2*2^j) a = decide (a < 2^j ∨ 7*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2^j ∨ 7*2^j ≤ a
    · rw [hE2 a ha c1]; symm; simp; omega
    · rw [m4 a (by omega) (by omega)]; symm; simp; omega
  have vm2 : ∀ a < 8*2^j, x (p - 2*2^j) a = decide (a < 2^j ∨ 7*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2^j ∨ 7*2^j ≤ a
    · rw [hEm2 a ha c1]; symm; simp; omega
    · rw [l4 a (by omega) (by omega)]; symm; simp; omega
  have v0 : ∀ a < 8*2^j, x p a = decide (a < 2^j ∨ (3*2^j ≤ a ∧ a < 5*2^j) ∨ 7*2^j ≤ a) := by
    intro a ha
    rw [hI a (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  intro r hr1 hr2 hmod a ha
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hq1 : -3 ≤ q := by
    by_contra hc
    have : (2:ℤ)^j * q ≤ 2^j * (-4) := mul_le_mul_of_nonneg_left (by omega) hgz.le
    linarith
  have hq2 : q ≤ 3 := by
    by_contra hc
    have : (2:ℤ)^j * 4 ≤ 2^j * q := mul_le_mul_of_nonneg_left (by omega) hgz.le
    linarith
  have hb8 : a / 2^j < 8 := by
    rw [Nat.div_lt_iff_lt_mul hgpos]; omega
  have hlo : 2^j * (a / 2^j) ≤ a := Nat.mul_div_le a _
  have hhi : a < 2^j * (a / 2^j) + 2^j := by
    have := Nat.lt_mul_div_succ a hgpos
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  generalize a / 2^j = b at hb8 hlo hhi ⊢
  interval_cases q
  · -- q = -3
    obtain rfl : r = p - 3*2^j := by linarith
    interval_cases b <;> (rw [vm3 _ (by omega), vm3 _ (by omega), decide_eq_decide]; omega)
  · obtain rfl : r = p - 2*2^j := by linarith
    interval_cases b <;> (rw [vm2 _ (by omega), vm2 _ (by omega), decide_eq_decide]; omega)
  · -- q = -1
    obtain rfl : r = p - 2^j := by linarith
    by_cases c1 : a < 2*2^j ∨ 6*2^j ≤ a
    · interval_cases b <;> first
        | omega
        | rw [(hT a (by omega) (by omega)).2, (hT _ (by omega) (by omega)).2]
    by_cases c2 : a < 3*2^j
    · obtain rfl : b = 2 := by interval_cases b <;> omega
      have e1 := f1 (a - 2*2^j) (by omega)
      rw [show 2*2^j + (a - 2*2^j) = a by omega, f2 (a - 2*2^j) (by omega)] at e1
      have e2 := f1 0 (by omega)
      rw [e1, show 2^j * 2 = 2*2^j + 0 by omega, e2]; rfl
    by_cases c3 : a < 4*2^j
    · obtain rfl : b = 3 := by interval_cases b <;> omega
      have e1 := f1 (a - 2*2^j) (by omega)
      rw [show 2*2^j + (a - 2*2^j) = a by omega, show 4*2^j + (a - 2*2^j) = 5*2^j + (a - 3*2^j) by omega,
        f3 (a - 3*2^j) (by omega)] at e1
      have e2 := f1 (2^j) (by omega)
      rw [e1, show 2^j * 3 = 2*2^j + 2^j by omega, e2, show 4*2^j + 2^j = 5*2^j by omega]
    · have e1 := l3 (6*2^j - 1 - a) (by omega)
      rw [show 6*2^j - 1 - (6*2^j - 1 - a) = a by omega] at e1
      interval_cases b <;> first
        | omega
        | (have e2 := l3 (2*2^j - 1) (by omega)
           rw [e1, show 2^j * 4 = 6*2^j - 1 - (2*2^j - 1) by omega, e2])
        | (have e2 := l3 (2^j - 1) (by omega)
           rw [e1, show 2^j * 5 = 6*2^j - 1 - (2^j - 1) by omega, e2])
  · obtain rfl : r = p := by linarith
    interval_cases b <;> (rw [v0 _ (by omega), v0 _ (by omega), decide_eq_decide]; omega)
  · -- q = 1
    obtain rfl : r = p + 2^j := by linarith
    by_cases c1 : a < 2*2^j ∨ 6*2^j ≤ a
    · interval_cases b <;> first
        | omega
        | rw [(hT a (by omega) (by omega)).1, (hT _ (by omega) (by omega)).1]
    by_cases c2 : a < 4*2^j
    · have e1 := m3 (a - 2*2^j) (by omega)
      rw [show 2*2^j + (a - 2*2^j) = a by omega] at e1
      interval_cases b <;> first
        | omega
        | (have e2 := m3 0 (by omega)
           rw [e1, show 2^j * 2 = 2*2^j + 0 by omega, e2])
        | (have e2 := m3 (2^j) (by omega)
           rw [e1, show 2^j * 3 = 2*2^j + 2^j by omega, e2])
    by_cases c3 : a < 5*2^j
    · obtain rfl : b = 4 := by interval_cases b <;> omega
      have e1 := f2 (a - 4*2^j) (by omega)
      rw [show 4*2^j + (a - 4*2^j) = a by omega] at e1
      rw [e1, show 2^j * 4 = 4*2^j by omega]
    · obtain rfl : b = 5 := by interval_cases b <;> omega
      have e1 := f3 (a - 5*2^j) (by omega)
      rw [show 5*2^j + (a - 5*2^j) = a by omega] at e1
      rw [e1, show 2^j * 5 = 5*2^j by omega]
  · obtain rfl : r = p + 2*2^j := by linarith
    interval_cases b <;> (rw [v2 _ (by omega), v2 _ (by omega), decide_eq_decide]; omega)
  · obtain rfl : r = p + 3*2^j := by linarith
    interval_cases b <;> (rw [v3 _ (by omega), v3 _ (by omega), decide_eq_decide]; omega)
