import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# cycle_power_dyadic_middle_island_block_neighbourhood_four_of_outer_full

Topic: combinatorics   Node: cecdcf93271d

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-04); no claim about the open problem itself.

Coarse island leaf on the window of radius 4g, no vertex-count hypothesis. Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a), suppose every class that contains an offset in the middle half [D/4, 3D/4) contains both outer quarters [0, D/4) and [3D/4, D) completely or is exactly the island [0, g) ∪ [3g, 5g) ∪ [7g, D), and suppose the class rooted at p is that island. Then every root r with |r - p| ≤ 4g and g dividing r - p carries a union of whole g-blocks: x r a = x r (g·⌊a/g⌋) for every a < D.
-/

theorem rt1g_four (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ a, 2*2^j ≤ a → a < 7*2^j → x (p + 4*2^j) a = false := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨h35, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have huniqJ1 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+1)) x (hexact (j+1) (by omega))
  have huniqJ2 := cycle_power_exact_pair_unique (2^(j+3)) (2^(j+2)) x (hexact (j+2) (by omega))
  -- p + 3g owns the rank-(j+1) pairs with left end in [p + 4g, p + 5g) and the rank-(j+2) pair at p + 4g
  have hv : p + 4*2^j + (0:ℤ) - ((2^j : ℕ):ℤ) = p + 3*2^j := by push_cast; ring
  have hown6 : ∀ c < 2^j, x (p + 4*2^j) c = true → x (p + 4*2^j) (c + 6*2^j) = true → False := by
    intro c hc hx0 hx1
    have h1 : x (p + 4*2^j + (c:ℤ) - (c:ℤ)) c = true := by rw [add_sub_cancel_right]; exact hx0
    have h2 : x (p + 4*2^j + (c:ℤ) - (c:ℤ)) (c + 2^(j+3) - 2^(j+1)) = true := by
      rw [add_sub_cancel_right, show c + 2^(j+3) - 2^(j+1) = c + 6*2^j by omega]; exact hx1
    have hv' : p + 4*2^j + (c:ℤ) - ((2^j + c : ℕ):ℤ) = p + 3*2^j := by push_cast; ring
    have h3 : x (p + 4*2^j + (c:ℤ) - ((2^j + c : ℕ):ℤ)) (2^j + c) = true := by
      rw [hv']; exact (hT3 _ (by omega)).1
    have h4 : x (p + 4*2^j + (c:ℤ) - ((2^j + c : ℕ):ℤ)) (2^j + c + 2^(j+3) - 2^(j+1)) = true := by
      rw [hv', show 2^j + c + 2^(j+3) - 2^(j+1) = 2^j + c + 6*2^j by omega]; exact (hT3 _ (by omega)).2
    have := huniqJ1 _ c (2^j + c) (by omega) (by omega) h1 h2 h3 h4
    omega
  intro a ha1 ha2
  by_contra hx
  rw [Bool.not_eq_false] at hx
  by_cases hb6 : 6*2^j ≤ a
  · have h0 := ((hparJ (p + 4*2^j)) (a - 6*2^j) (by omega)).1 (by omega)
      (by rw [show a - 6*2^j + 2^(j+3) - 2^(j+1) = a by omega]; exact hx)
    exact hown6 (a - 6*2^j) (by omega) h0 (by rw [show a - 6*2^j + 6*2^j = a by omega]; exact hx)
  rcases hF _ a (by omega) (by omega) hx with h | h
  · have h0 := (h 0 (by omega)).1
    have h6 := (h 0 (by omega)).2
    rw [show 0 + 3*2^(j+1) = 0 + 6*2^j by omega] at h6
    exact hown6 0 hgpos h0 h6
  · have e0 : x (p + 4*2^j) 0 = true := by rw [h 0 (by omega)]; simp
    have e4 : x (p + 4*2^j) (4*2^j) = true := by rw [h (4*2^j) (by omega)]; simp
    have h1 : x (p + 4*2^j + (0:ℤ) - ((0:ℕ):ℤ)) 0 = true := by simpa using e0
    have h2 : x (p + 4*2^j + (0:ℤ) - ((0:ℕ):ℤ)) (0 + 2^(j+3) - 2^(j+2)) = true := by
      rw [show 0 + 2^(j+3) - 2^(j+2) = 4*2^j by omega]; simpa using e4
    have h3 : x (p + 4*2^j + (0:ℤ) - ((2^j : ℕ):ℤ)) (2^j) = true := by
      rw [hv]; exact (hT3 _ (by omega)).1
    have h4 : x (p + 4*2^j + (0:ℤ) - ((2^j : ℕ):ℤ)) (2^j + 2^(j+3) - 2^(j+2)) = true := by
      rw [hv, show 2^j + 2^(j+3) - 2^(j+2) = 5*2^j + 0 by omega]; exact h35 0 hgpos
    have := huniqJ2 _ 0 (2^j) (by omega) (by omega) h1 h2 h3 h4
    omega

theorem rt1g_between (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (hA : ∀ b < 2^(j+3), (b < 2^j ∨ 7*2^j ≤ b) → x (p + 2^j) b = true)
    (hT3 : ∀ i < 2^j, x (p + 3*2^j) i = true ∧ x (p + 3*2^j) (i + 6*2^j) = true) :
    ∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p + 2*2^j) b = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hh : 2^j = 2 * 2^(j-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
    simp [pow_succ]; ring
  have hhpos : 0 < 2^(j-1) := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  obtain ⟨hG1, -⟩ := rt1f_anchor j x htight hexact (p + 2^j) hA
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

theorem rt1g_five (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ i < 2*2^j, x (p + 5*2^j) i = true ∧ x (p + 5*2^j) (i + 6*2^j) = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  obtain ⟨h35, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  obtain ⟨h323, h34, -, -⟩ := rt1f_mop j hj x htight hexact hcover hF p hI
  have hfour := rt1g_four j hj x htight hexact hcover hF p hI
  have hend := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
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
  -- the class at p + 3g: blocks 0..3 and 5..7, block 4 empty
  have h3t : ∀ b, b < 8*2^j → (b < 4*2^j ∨ 5*2^j ≤ b) → x (p + 3*2^j) b = true := by
    intro b hb hor
    by_cases c1 : b < 2*2^j
    · exact (hT3 b c1).1
    by_cases c2 : b < 4*2^j
    · have := h323 (b - 2*2^j) (by omega)
      rwa [show 2*2^j + (b - 2*2^j) = b by omega] at this
    by_cases c3 : b < 6*2^j
    · have := h35 (b - 5*2^j) (by omega)
      rwa [show 5*2^j + (b - 5*2^j) = b by omega] at this
    · have := (hT3 (b - 6*2^j) (by omega)).2
      rwa [show b - 6*2^j + 6*2^j = b by omega] at this
  have h3f : ∀ b, 4*2^j ≤ b → b < 5*2^j → x (p + 3*2^j) b = false := by
    intro b hb1 hb2
    have := h34 (b - 4*2^j) (by omega)
    rwa [show 4*2^j + (b - 4*2^j) = b by omega] at this
  have hOF : ∀ R : ℤ, (∀ i < 2^(j+1), x R i = true ∧ x R (i + 3*2^(j+1)) = true) →
      ∀ i < 2*2^j, x R i = true ∧ x R (i + 6*2^j) = true := by
    intro R h i hi
    have := h i (by omega)
    rw [show i + 3*2^(j+1) = i + 6*2^j by omega] at this; exact this
  -- two classes containing both outer quarters are rooted at least 2g apart
  have hM : ∀ (R1 R2 : ℤ) (s : ℕ), 0 < s → s < 2*2^j → R2 = R1 + (s:ℤ) →
      (∀ i < 2*2^j, x R1 i = true ∧ x R1 (i + 6*2^j) = true) →
      (∀ i < 2*2^j, x R2 i = true ∧ x R2 (i + 6*2^j) = true) → False := by
    intro R1 R2 s hs0 hs hR h1 h2
    have := hown6 R1 s hs (h1 s hs).1 (h1 s hs).2 0 R2 (by omega) (by omega) (h2 0 (by omega)).1 (h2 0 (by omega)).2
    omega
  -- no class rooted strictly between p + 3g and p + 5g has a middle offset
  have hNM : ∀ (R : ℤ) (e : ℕ), p + 3*2^j < R → R < p + 5*2^j → 2*2^j ≤ e → e < 6*2^j →
      x R e = true → False := by
    intro R e hR1 hR2 he1 he2 hx
    by_cases h4 : R = p + 4*2^j
    · rw [h4, hfour e he1 (by omega)] at hx; exact Bool.false_ne_true hx
    rcases hF R e (by omega) (by omega) hx with h | h
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 3*2^j + (s:ℤ) := ⟨(R - (p + 3*2^j)).toNat, by omega⟩
      exact hM (p + 3*2^j) R s (by omega) (by omega) hs hT3 (hOF R h)
    · obtain ⟨hit, hif⟩ := hisl R h
      by_cases hlt : R < p + 4*2^j
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, R + (s:ℤ) = p + 4*2^j := ⟨(p + 4*2^j - R).toNat, by omega⟩
        have e1 := hown4 (p + 3*2^j) (2^j) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
          (h3t _ (by omega) (Or.inr (by omega))) s R (by omega) (by omega)
          (hit s (by omega) (Or.inl (by omega))) (hit (s + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
        omega
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 3*2^j + (s:ℤ) := ⟨(R - (p + 3*2^j)).toNat, by omega⟩
        have e1 := hown4 (p + 3*2^j) s (by omega) (h3t _ (by omega) (Or.inl (by omega)))
          (h3t _ (by omega) (Or.inr (by omega))) 0 R (by omega) (by omega)
          (hit 0 (by omega) (Or.inl (by omega))) (hit (0 + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
        omega
  -- no island at p + 7g: its third left neighbour would contain block 2
  have hno7 : (∀ b < 2^(j+3), x (p + 7*2^j) b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) → False := by
    intro h
    obtain ⟨h1, -⟩ := rt1f_three_left j hj x htight hexact hcover hF (p + 7*2^j) h
    have h2 := h1 0 hgpos
    rw [show p + 7*2^j - 3*2^j = p + 4*2^j by ring] at h2
    rw [hfour (3*2^j - 1 - 0) (by omega) (by omega)] at h2
    exact Bool.false_ne_true h2
  -- no class rooted strictly between p + 5g and p + 7g contains both outer quarters: cover (p + 7g, p + 11g - 1)
  have hNoOF : ∀ R : ℤ, p + 5*2^j < R → R < p + 7*2^j →
      (∀ i < 2*2^j, x R i = true ∧ x R (i + 6*2^j) = true) → False := by
    intro R hR1 hR2 hRf
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j - 1) (by omega) (by omega) (p + 7*2^j)
    by_cases c1 : 2*2^j < a
    · by_cases c0 : a = 4*2^j
      · have hroot : p + 7*2^j - (a:ℤ) = p + 3*2^j := by omega
        rw [hroot, h3f a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
      · exact hNM (p + 7*2^j - (a:ℤ)) a (by omega) (by omega) (by omega) (by omega) ha0
    by_cases c2 : a = 2*2^j
    · have hroot : p + 7*2^j - (a:ℤ) = p + 5*2^j := by omega
      rw [hroot] at ha0
      rcases hF _ a (by omega) (by omega) ha0 with h | h
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 5*2^j + (s:ℤ) := ⟨(R - (p + 5*2^j)).toNat, by omega⟩
        exact hM (p + 5*2^j) R s (by omega) (by omega) hs (hOF _ h) hRf
      · rw [(hisl _ h).2 a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
    rcases hF _ (a + (4*2^j - 1)) (by omega) (by omega) ha1 with h | h
    · by_cases hr : p + 7*2^j - (a:ℤ) = R
      · rw [hr] at ha0 ha1
        have e1 := hown4 (p + 3*2^j) (4*2^j - 1) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
          (h3t _ (by omega) (Or.inr (by omega))) (a - 1) R (by omega) (by omega) (hRf (a - 1) (by omega)).1
          (by rw [show a - 1 + 4*2^j = a + (4*2^j - 1) by omega]; exact ha1)
        omega
      · rcases lt_or_gt_of_ne hr with hlt | hgt
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 7*2^j - (a:ℤ) + (s:ℤ) :=
            ⟨(R - (p + 7*2^j - (a:ℤ))).toNat, by omega⟩
          exact hM _ R s (by omega) (by omega) hs (hOF _ h) hRf
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + 7*2^j - (a:ℤ) = R + (s:ℤ) :=
            ⟨((p + 7*2^j - (a:ℤ)) - R).toNat, by omega⟩
          exact hM R _ s (by omega) (by omega) hs hRf (hOF _ h)
    · obtain ⟨hit, hif⟩ := hisl _ h
      by_cases ha_z : a = 0
      · apply hno7
        have hroot : p + 7*2^j - (a:ℤ) = p + 7*2^j := by omega
        rw [hroot] at h; exact h
      · have hag : a < 2^j := by
          by_contra hc
          rw [hif a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
        have e1 := hown4 (p + 3*2^j) (4*2^j - 1) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
          (h3t _ (by omega) (Or.inr (by omega))) (a - 1) (p + 7*2^j - (a:ℤ)) (by omega) (by omega)
          (hit (a - 1) (by omega) (Or.inl (by omega)))
          (hit (a - 1 + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
        omega
  -- cover (p + 7g - 1 - e, p + 11g + f): the coverer is p + 5g
  have hcov5 : ∀ e f : ℕ, e < 2^j → f < 2^j → (e = 0 ∨ f = 0) →
      ((e = 0 ∧ f = 0) ∨ (x (p + 5*2^j) (2*2^j - 1) = true ∧ x (p + 5*2^j) (6*2^j) = true)) →
      x (p + 5*2^j) (2*2^j - 1 - e) = true ∧ x (p + 5*2^j) (6*2^j + f) = true := by
    intro e f he hf hor hK
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j + 1 + e + f) (by omega) (by omega) (p + ((7*2^j - 1 - e : ℕ):ℤ))
    rcases lt_trichotomy a (2*2^j - 1 - e) with hlt | heq | hgt
    · exfalso
      by_cases hthin : 6*2^j ≤ a + (4*2^j + 1 + e + f)
      · -- a filler just right of p + 5g: a second owner of the rank-(j+1) pair (p + 7g - 1, p + 13g - 1)
        have he0 : e = 0 := by omega
        obtain ⟨hk1, hk2⟩ : x (p + 5*2^j) (2*2^j - 1) = true ∧ x (p + 5*2^j) (6*2^j) = true := by
          rcases hK with h | h
          · omega
          · exact h
        have hp := ((hparJ _) a (by omega)).2 (by omega) ha0
        rw [show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega] at hp
        have e1 := hown6 (p + 5*2^j) (2*2^j - 1) (by omega) hk1
          (by rw [show 2*2^j - 1 + 6*2^j = 2^(j+3) - 1 by omega]; exact (hend _).2) a _ (by omega) (by omega) ha0 hp
        omega
      · rcases hF _ (a + (4*2^j + 1 + e + f)) (by omega) (by omega) ha1 with h | h
        · exact hNoOF _ (by omega) (by omega) (hOF _ h)
        · obtain ⟨hit, hif⟩ := hisl _ h
          have hlt5 : a + (4*2^j + 1 + e + f) < 5*2^j := by
            by_contra hc
            rw [hif _ (by omega) (by omega)] at ha1; exact Bool.false_ne_true ha1
          have e1 := hown4 (p + 3*2^j) (4*2^j - 1) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
            (h3t _ (by omega) (Or.inr (by omega))) (a + e) _ (by omega) (by omega)
            (hit (a + e) (by omega) (Or.inl (by omega)))
            (hit (a + e + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
          omega
    · subst heq
      rw [show p + ((7*2^j - 1 - e : ℕ):ℤ) - ((2*2^j - 1 - e : ℕ):ℤ) = p + 5*2^j by omega] at ha0 ha1
      rw [show 2*2^j - 1 - e + (4*2^j + 1 + e + f) = 6*2^j + f by omega] at ha1
      exact ⟨ha0, ha1⟩
    · exfalso
      by_cases hmid : 2*2^j ≤ a
      · exact hNM _ a (by omega) (by omega) hmid (by omega) ha0
      · -- a filler just left of p + 5g with a block-6 offset: a second owner of the rank-(j+1) pair (p + 5g, p + 11g)
        have hf0 : f = 0 := by omega
        obtain ⟨hk1, hk2⟩ : x (p + 5*2^j) (2*2^j - 1) = true ∧ x (p + 5*2^j) (6*2^j) = true := by
          rcases hK with h | h
          · omega
          · exact h
        have hp := ((hparJ _) (a + 1 + e - 2*2^j) (by omega)).1 (by omega)
          (by rw [show a + 1 + e - 2*2^j + 2^(j+3) - 2^(j+1) = a + (4*2^j + 1 + e + f) by omega]; exact ha1)
        have e1 := hown6 (p + 5*2^j) 0 (by omega) (hend _).1 (by rw [Nat.zero_add]; exact hk2)
          (a + 1 + e - 2*2^j) _ (by omega) (by omega) hp
          (by rw [show a + 1 + e - 2*2^j + 6*2^j = a + (4*2^j + 1 + e + f) by omega]; exact ha1)
        omega
  obtain ⟨s1, s2⟩ := hcov5 0 0 hgpos hgpos (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
  have hK : x (p + 5*2^j) (2*2^j - 1) = true ∧ x (p + 5*2^j) (6*2^j) = true :=
    ⟨by simpa using s1, by simpa using s2⟩
  have hb6 : ∀ f < 2^j, x (p + 5*2^j) (6*2^j + f) = true :=
    fun f hf => (hcov5 0 f hgpos hf (Or.inl rfl) (Or.inr hK)).2
  have hb1 : ∀ e < 2^j, x (p + 5*2^j) (2*2^j - 1 - e) = true :=
    fun e he => (hcov5 e 0 he hgpos (Or.inr rfl) (Or.inr hK)).1
  intro i hi
  by_cases hig : i < 2^j
  · have h6 : x (p + 5*2^j) (i + 6*2^j) = true := by
      rw [show i + 6*2^j = 6*2^j + i by omega]; exact hb6 i hig
    refine ⟨?_, h6⟩
    exact ((hparJ _) i (by omega)).1 hig (by rw [show i + 2^(j+3) - 2^(j+1) = i + 6*2^j by omega]; exact h6)
  · have h1 : x (p + 5*2^j) i = true := by
      have := hb1 (2*2^j - 1 - i) (by omega)
      rwa [show 2*2^j - 1 - (2*2^j - 1 - i) = i by omega] at this
    refine ⟨h1, ?_⟩
    have := ((hparJ _) i (by omega)).2 (by omega) h1
    rwa [show i + 2^(j+3) - 2^(j+1) = i + 6*2^j by omega] at this

theorem rt1g_four_full (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p + 4*2^j) b = true) ∧
    (∀ a, 2^j ≤ a → a < 7*2^j → x (p + 4*2^j) a = false) ∧
    (∀ c < 2*2^j, x (p + 5*2^j) (4*2^j + c) = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hcast : ((2^j : ℕ) : ℤ) = (2:ℤ)^j := by push_cast; rfl
  obtain ⟨h35, hT3⟩ := rt1f_three j hj x htight hexact hcover hF p hI
  obtain ⟨h323, -, -, -⟩ := rt1f_mop j hj x htight hexact hcover hF p hI
  have hfour := rt1g_four j hj x htight hexact hcover hF p hI
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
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
  refine ⟨?_, ?_, ?_⟩
  · have hb := rt1g_between j hj x htight hexact hcover (p + 2*2^j)
      (by
        intro b hb hor
        rw [show p + 2*2^j + 2^j = p + 3*2^j by ring]
        rcases hor with h | h
        · exact (hT3 b (by omega)).1
        · have := (hT3 (b - 6*2^j) (by omega)).2
          rwa [show b - 6*2^j + 6*2^j = b by omega] at this)
      (by
        intro i hi
        rw [show p + 2*2^j + 3*2^j = p + 5*2^j by ring]
        exact h5 i (by omega))
    rw [show p + 2*2^j + 2*2^j = p + 4*2^j by ring] at hb
    exact hb
  · intro a ha1 ha2
    by_cases h2 : 2*2^j ≤ a
    · exact hfour a h2 ha2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hp := ((hparJ _) a (by omega)).2 (by omega) hx
    rw [show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega] at hp
    have e1 := hown6 (p + 5*2^j) (a - 2^j) (by omega) (h5 _ (by omega)).1 (h5 _ (by omega)).2
      a (p + 4*2^j) (by omega) (by omega) hx hp
    omega
  · intro c hc
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have e1 := hown4 (p + 3*2^j) (2*2^j + c) (by omega)
      (by have := h323 c hc; exact this)
      (by have := (hT3 (c) hc).2; rwa [show c + 6*2^j = 2*2^j + c + 4*2^j by omega] at this)
      c (p + 5*2^j) (by omega) (by omega) (h5 c hc).1
      (by rw [show c + 4*2^j = 4*2^j + c by omega]; exact hx)
    omega

theorem rt1g_five_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ i < 2*2^j, x (p - 5*2^j) i = true ∧ x (p - 5*2^j) (i + 6*2^j) = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e5 : 2*p - (p + 5*2^j) = p - 5*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  have h := rt1g_five j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  intro i hi
  have ha := h (2*2^j - 1 - i) (by omega)
  simp only [e5] at ha
  rw [show 2^(j+3) - 1 - (2*2^j - 1 - i) = i + 6*2^j by omega,
    show 2^(j+3) - 1 - (2*2^j - 1 - i + 6*2^j) = i by omega] at ha
  exact ⟨ha.2, ha.1⟩

theorem rt1g_four_full_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p - 4*2^j) b = true) ∧
    (∀ a, 2^j ≤ a → a < 7*2^j → x (p - 4*2^j) a = false) ∧
    (∀ c < 2*2^j, x (p - 5*2^j) (4*2^j - 1 - c) = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e4 : 2*p - (p + 4*2^j) = p - 4*2^j := by ring
  have e5 : 2*p - (p + 5*2^j) = p - 5*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2, h3⟩ := rt1g_four_full j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hor
    have ha := h1 (2^(j+3) - 1 - b) (by omega) (by omega)
    simp only [e4] at ha
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - b) = b by omega] at ha
    exact ha
  · intro a ha1 ha2
    have ha := h2 (2^(j+3) - 1 - a) (by omega) (by omega)
    simp only [e4] at ha
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - a) = a by omega] at ha
    exact ha
  · intro c hc
    have ha := h3 c hc
    simp only [e5] at ha
    rw [show 2^(j+3) - 1 - (4*2^j + c) = 4*2^j - 1 - c by omega] at ha
    exact ha

theorem cycle_power_dyadic_middle_island_block_neighbourhood_four_of_outer_full (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ r : ℤ, p - 4*2^j ≤ r → r ≤ p + 4*2^j → (r - p) % 2^j = 0 →
      ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  obtain ⟨a1, a2, -⟩ := rt1g_four_full j hj x htight hexact hcover hF p hI
  obtain ⟨b1, b2, -⟩ := rt1g_four_full_left j hj x htight hexact hcover hF p hI
  have v4 : ∀ a < 8*2^j, x (p + 4*2^j) a = decide (a < 2^j ∨ 7*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2^j ∨ 7*2^j ≤ a
    · rw [a1 a ha c1]; symm; simp; omega
    · rw [a2 a (by omega) (by omega)]; symm; simp; omega
  have vm4 : ∀ a < 8*2^j, x (p - 4*2^j) a = decide (a < 2^j ∨ 7*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2^j ∨ 7*2^j ≤ a
    · rw [b1 a ha c1]; symm; simp; omega
    · rw [b2 a (by omega) (by omega)]; symm; simp; omega
  intro r hr1 hr2 hmod a ha
  have hb8 : a / 2^j < 8 := by
    rw [Nat.div_lt_iff_lt_mul hgpos]; omega
  have hlo : 2^j * (a / 2^j) ≤ a := Nat.mul_div_le a _
  have hhi : a < 2^j * (a / 2^j) + 2^j := by
    have := Nat.lt_mul_div_succ a hgpos
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  by_cases c4 : r = p + 4*2^j
  · subst c4
    generalize a / 2^j = b at hb8 hlo hhi ⊢
    interval_cases b <;> (rw [v4 _ (by omega), v4 _ (by omega), decide_eq_decide]; omega)
  by_cases cm4 : r = p - 4*2^j
  · subst cm4
    generalize a / 2^j = b at hb8 hlo hhi ⊢
    interval_cases b <;> (rw [vm4 _ (by omega), vm4 _ (by omega), decide_eq_decide]; omega)
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hq1 : -3 ≤ q := by
    by_contra hc
    have : (2:ℤ)^j * q ≤ 2^j * (-4) := mul_le_mul_of_nonneg_left (by omega) hgz.le
    exact cm4 (by linarith)
  have hq2 : q ≤ 3 := by
    by_contra hc
    have : (2:ℤ)^j * 4 ≤ 2^j * q := mul_le_mul_of_nonneg_left (by omega) hgz.le
    exact c4 (by linarith)
  have h3a : (2:ℤ)^j * (-3) ≤ 2^j * q := mul_le_mul_of_nonneg_left hq1 hgz.le
  have h3b : (2:ℤ)^j * q ≤ 2^j * 3 := mul_le_mul_of_nonneg_left hq2 hgz.le
  exact cycle_power_dyadic_middle_island_block_neighbourhood_three_of_outer_full j hj x htight hexact hcover hF p hI r (by linarith) (by linarith) hmod a ha
