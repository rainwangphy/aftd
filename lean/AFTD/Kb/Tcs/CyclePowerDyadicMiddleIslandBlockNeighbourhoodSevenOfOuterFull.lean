import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodFourOfOuterFull
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# cycle_power_dyadic_middle_island_block_neighbourhood_seven_of_outer_full

Topic: combinatorics   Node: 5092e63ea900

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-04); no claim about the open problem itself.

Coarse island leaf on the full window of radius 7g, no vertex-count hypothesis. Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a), suppose every class that contains an offset in the middle half [D/4, 3D/4) contains both outer quarters [0, D/4) and [3D/4, D) completely or is exactly the island [0, g) ∪ [3g, 5g) ∪ [7g, D), and suppose the class rooted at p is that island. Then every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks: x r a = x r (g·⌊a/g⌋) for every a < D.
-/

theorem rt1g_gaps (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ (R : ℤ) (e : ℕ), p + 3*2^j < R → R < p + 5*2^j → 2*2^j ≤ e → e < 6*2^j → x R e = true → False) ∧
    (∀ R : ℤ, p + 5*2^j < R → R < p + 7*2^j →
      (∀ i < 2*2^j, x R i = true ∧ x R (i + 6*2^j) = true) → False) ∧
    ((∀ b < 2^(j+3), x (p + 7*2^j) b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) → False) := by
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
  exact ⟨hNM, hNoOF, hno7⟩

theorem rt1g_six_empty (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ a, 2*2^j ≤ a → a < 7*2^j → x (p + 6*2^j) a = false := by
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
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  have hown6' : ∀ c < 2^j, x (p + 6*2^j) c = true → x (p + 6*2^j) (c + 6*2^j) = true → False := by
    intro c hc hx0 hx1
    have := hown6 (p + 5*2^j) (2^j + c) (by omega) (h5 _ (by omega)).1 (h5 _ (by omega)).2 c (p + 6*2^j)
      (by omega) (by omega) hx0 hx1
    omega
  intro a ha1 ha2
  by_contra hx
  rw [Bool.not_eq_false] at hx
  by_cases hb6 : 6*2^j ≤ a
  · have h0 := ((hparJ (p + 6*2^j)) (a - 6*2^j) (by omega)).1 (by omega)
      (by rw [show a - 6*2^j + 2^(j+3) - 2^(j+1) = a by omega]; exact hx)
    exact hown6' (a - 6*2^j) (by omega) h0 (by rw [show a - 6*2^j + 6*2^j = a by omega]; exact hx)
  rcases hF _ a (by omega) (by omega) hx with h | h
  · exact hown6' 0 hgpos (hOF _ h 0 (by omega)).1 (hOF _ h 0 (by omega)).2
  · obtain ⟨hit, hif⟩ := hisl _ h
    have := hown4 (p + 3*2^j) (3*2^j) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
      (h3t _ (by omega) (Or.inr (by omega))) 0 (p + 6*2^j) (by omega) (by omega)
      (hit 0 (by omega) (Or.inl (by omega))) (hit (0 + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
    omega

theorem rt1g_seven (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ i < 2*2^j, x (p + 7*2^j) i = true ∧ x (p + 7*2^j) (i + 6*2^j) = true) ∧
    (∀ c < 2*2^j, x (p + 7*2^j) (2*2^j + c) = true) := by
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
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  obtain ⟨hNM, hNoOF, hno7⟩ := rt1g_gaps j hj x htight hexact hcover hF p hI
  obtain ⟨-, -, a3⟩ := rt1g_four_full j hj x htight hexact hcover hF p hI
  have hT := rt1f_t2 j hj x htight hexact hcover hF p hI
  obtain ⟨-, -, -, m4⟩ := rt1f_mop j hj x htight hexact hcover hF p hI
  have hE2 := rt1f_two_full j hj x htight hexact hcover hF p hI
  have hTp : ∀ i < 2*2^j, x (p + 2^j) i = true ∧ x (p + 2^j) (i + 6*2^j) = true :=
    fun i hi => ⟨(hT i (by omega) (by omega)).1, (hT (i + 6*2^j) (by omega) (by omega)).1⟩
  -- no class rooted strictly between p + g and p + 3g has a middle offset
  have hlow : ∀ (R : ℤ) (e : ℕ), p + 2^j < R → R < p + 3*2^j → 2*2^j ≤ e → e < 6*2^j → x R e = true → False := by
    intro R e hR1 hR2 he1 he2 hx
    by_cases h2 : R = p + 2*2^j
    · rw [h2, m4 e (by omega) (by omega)] at hx; exact Bool.false_ne_true hx
    rcases hF R e (by omega) (by omega) hx with h | h
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 2^j + (s:ℤ) := ⟨(R - (p + 2^j)).toNat, by omega⟩
      exact hM (p + 2^j) R s (by omega) (by omega) hs hTp (hOF R h)
    · obtain ⟨hit, hif⟩ := hisl R h
      by_cases hlt : R < p + 2*2^j
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 2^j + (s:ℤ) := ⟨(R - (p + 2^j)).toNat, by omega⟩
        have e1 := hownj (p + 2^j) s (by omega) (hTp s (by omega)).1
          (by have := (hTp (s + 2^j) (by omega)).2; rwa [show s + 2^j + 6*2^j = s + 7*2^j by omega] at this)
          0 R (by omega) (by omega) (hit 0 (by omega) (Or.inl (by omega)))
          (hit (0 + 7*2^j) (by omega) (Or.inr (Or.inr (by omega))))
        omega
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, R = p + 2*2^j + (s:ℤ) := ⟨(R - (p + 2*2^j)).toNat, by omega⟩
        have e1 := hownj (p + 2*2^j) s (by omega) (hE2 s (by omega) (Or.inl (by omega)))
          (hE2 (s + 7*2^j) (by omega) (Or.inr (by omega)))
          0 R (by omega) (by omega) (hit 0 (by omega) (Or.inl (by omega)))
          (hit (0 + 7*2^j) (by omega) (Or.inr (Or.inr (by omega))))
        omega
  -- cover (p + 7g, p + 9g + c): the coverer is p + 7g
  have hcov7 : ∀ c < 2*2^j, x (p + 7*2^j) (2*2^j + c) = true := by
    intro c hc
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (2*2^j + c) (by omega) (by omega) (p + 7*2^j)
    by_cases hz : a = 0
    · have hroot : p + 7*2^j - (a:ℤ) = p + 7*2^j := by omega
      rw [hroot, hz, Nat.zero_add] at ha1; exact ha1
    exfalso
    by_cases c1 : a < 2*2^j
    · rcases hF _ (a + (2*2^j + c)) (by omega) (by omega) ha1 with h | h
      · exact hNoOF _ (by omega) (by omega) (hOF _ h)
      · obtain ⟨hit, hif⟩ := hisl _ h
        have hag : a < 2^j := by
          by_contra hc'
          rw [hif a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
        have e1 := hown4 (p + 3*2^j) (4*2^j - 1) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
          (h3t _ (by omega) (Or.inr (by omega))) (a - 1) (p + 7*2^j - (a:ℤ)) (by omega) (by omega)
          (hit (a - 1) (by omega) (Or.inl (by omega)))
          (hit (a - 1 + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
        omega
    by_cases c2 : a = 2*2^j
    · have hroot : p + 7*2^j - (a:ℤ) = p + 5*2^j := by omega
      rw [hroot, show a + (2*2^j + c) = 4*2^j + c by omega, a3 c hc] at ha1
      exact Bool.false_ne_true ha1
    by_cases c3 : a < 4*2^j
    · exact hNM _ a (by omega) (by omega) (by omega) (by omega) ha0
    by_cases c4 : a = 4*2^j
    · have hroot : p + 7*2^j - (a:ℤ) = p + 3*2^j := by omega
      rw [hroot, h3f a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
    · exact hlow _ a (by omega) (by omega) (by omega) (by omega) ha0
  have h2g := hcov7 0 (by omega)
  rw [Nat.add_zero] at h2g
  refine ⟨?_, hcov7⟩
  rcases hF _ (2*2^j) (by omega) (by omega) h2g with h | h
  · exact hOF _ h
  · exact (hno7 h).elim

theorem rt1g_six_full (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p + 6*2^j) b = true) ∧
    (∀ a, 2^j ≤ a → a < 7*2^j → x (p + 6*2^j) a = false) := by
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
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  obtain ⟨h7, -⟩ := rt1g_seven j hj x htight hexact hcover hF p hI
  have h6 := rt1g_six_empty j hj x htight hexact hcover hF p hI
  refine ⟨?_, ?_⟩
  · have hb := rt1g_between j hj x htight hexact hcover (p + 4*2^j)
      (by
        intro b hb hor
        rw [show p + 4*2^j + 2^j = p + 5*2^j by ring]
        rcases hor with h | h
        · exact (h5 b (by omega)).1
        · have := (h5 (b - 6*2^j) (by omega)).2
          rwa [show b - 6*2^j + 6*2^j = b by omega] at this)
      (by
        intro i hi
        rw [show p + 4*2^j + 3*2^j = p + 7*2^j by ring]
        exact h7 i (by omega))
    rw [show p + 4*2^j + 2*2^j = p + 6*2^j by ring] at hb
    exact hb
  · intro a ha1 ha2
    by_cases h2 : 2*2^j ≤ a
    · exact h6 a h2 ha2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    have hp := ((hparJ _) a (by omega)).2 (by omega) hx
    rw [show a + 2^(j+3) - 2^(j+1) = a + 6*2^j by omega] at hp
    have e1 := hown6 (p + 7*2^j) (a - 2^j) (by omega) (h7 _ (by omega)).1 (h7 _ (by omega)).2
      a (p + 6*2^j) (by omega) (by omega) hx hp
    omega

theorem rt1g_five_uniform (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ e < 2^j, x (p + 5*2^j) (2*2^j + e) = x (p + 5*2^j) (2*2^j)) ∧
    (∀ e < 2^j, x (p + 5*2^j) (3*2^j + e) = x (p + 5*2^j) (3*2^j)) := by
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
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  obtain ⟨hNM, hNoOF, hno7⟩ := rt1g_gaps j hj x htight hexact hcover hF p hI
  obtain ⟨-, -, a3⟩ := rt1g_four_full j hj x htight hexact hcover hF p hI
  obtain ⟨h7, h723⟩ := rt1g_seven j hj x htight hexact hcover hF p hI
  have h6 := rt1g_six_empty j hj x htight hexact hcover hF p hI
  -- no island at p + 8g: its third left neighbour would contain block 5
  have hno8 : (∀ b < 2^(j+3), x (p + 8*2^j) b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) → False := by
    intro h
    obtain ⟨l1, -, -, -⟩ := rt1f_mop_left j hj x htight hexact hcover hF (p + 8*2^j) h
    have h2 := l1 0 (by omega)
    rw [show p + 8*2^j - 3*2^j = p + 5*2^j by ring] at h2
    have h3 := a3 (2*2^j - 1) (by omega)
    rw [show 4*2^j + (2*2^j - 1) = 6*2^j - 1 - 0 by omega] at h3
    rw [h3] at h2; exact Bool.false_ne_true h2
  -- no island rooted strictly between Q and Q + g when Q contains both outer quarters
  have hnear : ∀ (Q R : ℤ) (s : ℕ), 0 < s → s < 2^j → R = Q + (s:ℤ) →
      (∀ i < 2*2^j, x Q i = true ∧ x Q (i + 6*2^j) = true) →
      (∀ b < 2^(j+3), x R b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) → False := by
    intro Q R s hs0 hs hR hQ h
    obtain ⟨hit, hif⟩ := hisl R h
    have e1 := hownj Q s hs (hQ s (by omega)).1
      (by have := (hQ (s + 2^j) (by omega)).2; rwa [show s + 2^j + 6*2^j = s + 7*2^j by omega] at this)
      0 R (by omega) (by omega) (hit 0 (by omega) (Or.inl (by omega)))
      (hit (0 + 7*2^j) (by omega) (Or.inr (Or.inr (by omega))))
    omega
  -- cover (p + 7g + c, p + 11g + c + e)
  have hup : ∀ c e : ℕ, (c = 0 ∨ c = 2^j) → e < 2^j →
      x (p + 5*2^j) (2*2^j + c + e) = true → x (p + 5*2^j) (2*2^j + c) = true := by
    intro c e hc he hx
    by_contra hn
    rw [Bool.not_eq_true] at hn
    have he0 : 0 < e := by
      by_contra h0
      have : e = 0 := by omega
      rw [this, Nat.add_zero, hn] at hx; exact Bool.false_ne_true hx
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j + e) (by omega) (by omega) (p + ((7*2^j + c : ℕ):ℤ))
    by_cases k1 : a < c
    · rcases hF _ (a + (4*2^j + e)) (by omega) (by omega) ha1 with h | h
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 7*2^j + (s:ℤ) := ⟨c - a, by omega⟩
        exact hM (p + 7*2^j) _ s (by omega) (by omega) hs h7 (hOF _ h)
      · by_cases hz : a = 0
        · apply hno8
          have hroot : p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 8*2^j := by omega
          rw [hroot] at h; exact h
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 7*2^j + (s:ℤ) := ⟨c - a, by omega⟩
          exact hnear (p + 7*2^j) _ s (by omega) (by omega) hs h7 h
    by_cases k2 : a = c
    · have hroot : p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 7*2^j := by omega
      rw [hroot] at ha1
      have e1 := hown4 (p + 5*2^j) (2*2^j + c + e) (by omega) hx
        (by have := (h5 (c + e) (by omega)).2; rwa [show c + e + 6*2^j = 2*2^j + c + e + 4*2^j by omega] at this)
        (c + e) (p + 7*2^j) (by omega) (by omega) (h7 (c + e) (by omega)).1
        (by rw [show c + e + 4*2^j = a + (4*2^j + e) by omega]; exact ha1)
      omega
    by_cases k3 : a < c + 2*2^j
    · by_cases k6 : a = c + 2^j
      · have hroot : p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 6*2^j := by omega
        rw [hroot, h6 _ (by omega) (by omega)] at ha1; exact Bool.false_ne_true ha1
      by_cases kmid : a + (4*2^j + e) < 6*2^j
      · rcases hF _ (a + (4*2^j + e)) (by omega) (by omega) ha1 with h | h
        · exact hNoOF _ (by omega) (by omega) (hOF _ h)
        · obtain ⟨hit, hif⟩ := hisl _ h
          have hlt5 : a + (4*2^j + e) < 5*2^j := by
            by_contra hc'
            rw [hif _ (by omega) (by omega)] at ha1; exact Bool.false_ne_true ha1
          have hc0 : c = 0 := by omega
          have e1 := hown4 (p + 3*2^j) (4*2^j - 1) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
            (h3t _ (by omega) (Or.inr (by omega))) (a - 1) _ (by omega) (by omega)
            (hit (a - 1) (by omega) (Or.inl (by omega)))
            (hit (a - 1 + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
          omega
      by_cases kA : 2*2^j ≤ a
      · rcases hF _ a (by omega) (by omega) ha0 with h | h
        · exact hNoOF _ (by omega) (by omega) (hOF _ h)
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 5*2^j + (s:ℤ) :=
            ⟨2*2^j + c - a, by omega⟩
          exact hnear (p + 5*2^j) _ s (by omega) (by omega) hs h5 h
      · have hp := ((hparJ _) (a + e - 2*2^j) (by omega)).1 (by omega)
          (by rw [show a + e - 2*2^j + 2^(j+3) - 2^(j+1) = a + (4*2^j + e) by omega]; exact ha1)
        have e1 := hown6 (p + 5*2^j) (c + e) (by omega) (h5 _ (by omega)).1 (h5 _ (by omega)).2
          (a + e - 2*2^j) _ (by omega) (by omega) hp
          (by rw [show a + e - 2*2^j + 6*2^j = a + (4*2^j + e) by omega]; exact ha1)
        omega
    by_cases k4 : a = c + 2*2^j
    · have hroot : p + ((7*2^j + c : ℕ):ℤ) - (a:ℤ) = p + 5*2^j := by omega
      rw [hroot, k4, show c + 2*2^j = 2*2^j + c by omega, hn] at ha0; exact Bool.false_ne_true ha0
    · exact hNM _ a (by omega) (by omega) (by omega) (by omega) ha0
  -- cover (p + 7g + c + e, p + 11g + c)
  have hdown : ∀ c e : ℕ, (c = 0 ∨ c = 2^j) → e < 2^j →
      x (p + 5*2^j) (2*2^j + c) = true → x (p + 5*2^j) (2*2^j + c + e) = true := by
    intro c e hc he hx
    by_contra hn
    rw [Bool.not_eq_true] at hn
    have he0 : 0 < e := by
      by_contra h0
      have : e = 0 := by omega
      rw [this, Nat.add_zero, hx] at hn; exact absurd hn (by decide)
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j - e) (by omega) (by omega) (p + ((7*2^j + c + e : ℕ):ℤ))
    by_cases k1 : a < c + e
    · rcases hF _ (a + (4*2^j - e)) (by omega) (by omega) ha1 with h | h
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 7*2^j + (s:ℤ) :=
          ⟨c + e - a, by omega⟩
        exact hM (p + 7*2^j) _ s (by omega) (by omega) hs h7 (hOF _ h)
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 7*2^j + (s:ℤ) :=
          ⟨c + e - a, by omega⟩
        by_cases hs1 : s < 2^j
        · exact hnear (p + 7*2^j) _ s (by omega) hs1 hs h7 h
        by_cases hs2 : s = 2^j
        · apply hno8
          have hroot : p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 8*2^j := by omega
          rw [hroot] at h; exact h
        · obtain ⟨hit, hif⟩ := hisl _ h
          have e1 := hown4 (p + 7*2^j) (2*2^j) (by omega)
            (by have := h723 0 (by omega); rwa [Nat.add_zero] at this)
            (by have := (h7 0 (by omega)).2; rwa [show 0 + 6*2^j = 2*2^j + 4*2^j by omega] at this)
            (2*2^j - s) _ (by omega) (by omega)
            (hit (2*2^j - s) (by omega) (Or.inl (by omega)))
            (hit (2*2^j - s + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
          omega
    by_cases k2 : a = c + e
    · have hroot : p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 7*2^j := by omega
      rw [hroot] at ha1
      have e1 := hown4 (p + 5*2^j) (2*2^j + c) (by omega) hx
        (by have := (h5 c (by omega)).2; rwa [show c + 6*2^j = 2*2^j + c + 4*2^j by omega] at this)
        c (p + 7*2^j) (by omega) (by omega) (h7 c (by omega)).1
        (by rw [show c + 4*2^j = a + (4*2^j - e) by omega]; exact ha1)
      omega
    by_cases k3 : a < c + e + 2*2^j
    · by_cases k6 : a = c + e + 2^j
      · have hroot : p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 6*2^j := by omega
        rw [hroot, h6 _ (by omega) (by omega)] at ha1; exact Bool.false_ne_true ha1
      by_cases kmid : a + (4*2^j - e) < 6*2^j
      · rcases hF _ (a + (4*2^j - e)) (by omega) (by omega) ha1 with h | h
        · exact hNoOF _ (by omega) (by omega) (hOF _ h)
        · obtain ⟨hit, hif⟩ := hisl _ h
          have hlt5 : a + (4*2^j - e) < 5*2^j := by
            by_contra hc'
            rw [hif _ (by omega) (by omega)] at ha1; exact Bool.false_ne_true ha1
          have hag : a < 2^j := by
            by_contra hc'
            rw [hif a (by omega) (by omega)] at ha0; exact Bool.false_ne_true ha0
          have hc0 : c = 0 := by omega
          have e1 := hown4 (p + 3*2^j) (4*2^j - 1) (by omega) (h3t _ (by omega) (Or.inl (by omega)))
            (h3t _ (by omega) (Or.inr (by omega))) (a - e - 1) _ (by omega) (by omega)
            (hit (a - e - 1) (by omega) (Or.inl (by omega)))
            (hit (a - e - 1 + 4*2^j) (by omega) (Or.inr (Or.inl (by omega))))
          omega
      · rcases hF _ a (by omega) (by omega) ha0 with h | h
        · exact hNoOF _ (by omega) (by omega) (hOF _ h)
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 5*2^j + (s:ℤ) :=
            ⟨2*2^j + c + e - a, by omega⟩
          exact hnear (p + 5*2^j) _ s (by omega) (by omega) hs h5 h
    by_cases k4 : a = c + e + 2*2^j
    · have hroot : p + ((7*2^j + c + e : ℕ):ℤ) - (a:ℤ) = p + 5*2^j := by omega
      rw [hroot, k4, show c + e + 2*2^j = 2*2^j + c + e by omega, hn] at ha0; exact Bool.false_ne_true ha0
    · exact hNM _ a (by omega) (by omega) (by omega) (by omega) ha0
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have := hup 0 e (Or.inl rfl) he (by rw [Nat.add_zero]; exact h)
      rwa [Nat.add_zero] at this
    · intro h
      have := hdown 0 e (Or.inl rfl) he (by rw [Nat.add_zero]; exact h)
      rwa [Nat.add_zero] at this
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have := hup (2^j) e (Or.inr rfl) he (by rw [show 2*2^j + 2^j + e = 3*2^j + e by omega]; exact h)
      rwa [show 2*2^j + 2^j = 3*2^j by omega] at this
    · intro h
      have := hdown (2^j) e (Or.inr rfl) he (by rw [show 2*2^j + 2^j = 3*2^j by omega]; exact h)
      rwa [show 2*2^j + 2^j + e = 3*2^j + e by omega] at this

theorem rt1g_five_uniform_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ e < 2^j, x (p - 5*2^j) (6*2^j - 1 - e) = x (p - 5*2^j) (6*2^j - 1)) ∧
    (∀ e < 2^j, x (p - 5*2^j) (5*2^j - 1 - e) = x (p - 5*2^j) (5*2^j - 1)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e5 : 2*p - (p + 5*2^j) = p - 5*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2⟩ := rt1g_five_uniform j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨?_, ?_⟩
  · intro e he
    have ha := h1 e he
    simp only [e5] at ha
    rw [show 2^(j+3) - 1 - (2*2^j + e) = 6*2^j - 1 - e by omega,
      show 2^(j+3) - 1 - 2*2^j = 6*2^j - 1 by omega] at ha
    exact ha
  · intro e he
    have ha := h2 e he
    simp only [e5] at ha
    rw [show 2^(j+3) - 1 - (3*2^j + e) = 5*2^j - 1 - e by omega,
      show 2^(j+3) - 1 - 3*2^j = 5*2^j - 1 by omega] at ha
    exact ha

theorem rt1g_six_full_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ b < 8*2^j, (b < 2^j ∨ 7*2^j ≤ b) → x (p - 6*2^j) b = true) ∧
    (∀ a, 2^j ≤ a → a < 7*2^j → x (p - 6*2^j) a = false) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e6 : 2*p - (p + 6*2^j) = p - 6*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  obtain ⟨h1, h2⟩ := rt1g_six_full j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  refine ⟨?_, ?_⟩
  · intro b hb hor
    have ha := h1 (2^(j+3) - 1 - b) (by omega) (by omega)
    simp only [e6] at ha
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - b) = b by omega] at ha
    exact ha
  · intro a ha1 ha2
    have ha := h2 (2^(j+3) - 1 - a) (by omega) (by omega)
    simp only [e6] at ha
    rw [show 2^(j+3) - 1 - (2^(j+3) - 1 - a) = a by omega] at ha
    exact ha

theorem rt1g_uniform6 (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ r : ℤ, p - 6*2^j ≤ r → r ≤ p + 6*2^j → (r - p) % 2^j = 0 →
      ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  have h5l := rt1g_five_left j hj x htight hexact hcover hF p hI
  obtain ⟨-, -, a3⟩ := rt1g_four_full j hj x htight hexact hcover hF p hI
  obtain ⟨-, -, b3⟩ := rt1g_four_full_left j hj x htight hexact hcover hF p hI
  obtain ⟨u1, u2⟩ := rt1g_five_uniform j hj x htight hexact hcover hF p hI
  obtain ⟨w1, w2⟩ := rt1g_five_uniform_left j hj x htight hexact hcover hF p hI
  obtain ⟨s1, s2⟩ := rt1g_six_full j hj x htight hexact hcover hF p hI
  obtain ⟨t1, t2⟩ := rt1g_six_full_left j hj x htight hexact hcover hF p hI
  have v6 : ∀ a < 8*2^j, x (p + 6*2^j) a = decide (a < 2^j ∨ 7*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2^j ∨ 7*2^j ≤ a
    · rw [s1 a ha c1]; symm; simp; omega
    · rw [s2 a (by omega) (by omega)]; symm; simp; omega
  have vm6 : ∀ a < 8*2^j, x (p - 6*2^j) a = decide (a < 2^j ∨ 7*2^j ≤ a) := by
    intro a ha
    by_cases c1 : a < 2^j ∨ 7*2^j ≤ a
    · rw [t1 a ha c1]; symm; simp; omega
    · rw [t2 a (by omega) (by omega)]; symm; simp; omega
  have v5t : ∀ a < 8*2^j, (a < 2*2^j ∨ 6*2^j ≤ a) → x (p + 5*2^j) a = true := by
    intro a ha hor
    rcases hor with h | h
    · exact (h5 a h).1
    · have := (h5 (a - 6*2^j) (by omega)).2
      rwa [show a - 6*2^j + 6*2^j = a by omega] at this
  have v5f : ∀ a, 4*2^j ≤ a → a < 6*2^j → x (p + 5*2^j) a = false := by
    intro a h1 h2
    have := a3 (a - 4*2^j) (by omega)
    rwa [show 4*2^j + (a - 4*2^j) = a by omega] at this
  have vm5t : ∀ a < 8*2^j, (a < 2*2^j ∨ 6*2^j ≤ a) → x (p - 5*2^j) a = true := by
    intro a ha hor
    rcases hor with h | h
    · exact (h5l a h).1
    · have := (h5l (a - 6*2^j) (by omega)).2
      rwa [show a - 6*2^j + 6*2^j = a by omega] at this
  have vm5f : ∀ a, 2*2^j ≤ a → a < 4*2^j → x (p - 5*2^j) a = false := by
    intro a h1 h2
    have := b3 (4*2^j - 1 - a) (by omega)
    rwa [show 4*2^j - 1 - (4*2^j - 1 - a) = a by omega] at this
  intro r hr1 hr2 hmod a ha
  have hb8 : a / 2^j < 8 := by
    rw [Nat.div_lt_iff_lt_mul hgpos]; omega
  have hlo : 2^j * (a / 2^j) ≤ a := Nat.mul_div_le a _
  have hhi : a < 2^j * (a / 2^j) + 2^j := by
    have := Nat.lt_mul_div_succ a hgpos
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  by_cases c6 : r = p + 6*2^j
  · subst c6
    generalize a / 2^j = b at hb8 hlo hhi ⊢
    interval_cases b <;> (rw [v6 _ (by omega), v6 _ (by omega), decide_eq_decide]; omega)
  by_cases cm6 : r = p - 6*2^j
  · subst cm6
    generalize a / 2^j = b at hb8 hlo hhi ⊢
    interval_cases b <;> (rw [vm6 _ (by omega), vm6 _ (by omega), decide_eq_decide]; omega)
  by_cases c5 : r = p + 5*2^j
  · subst c5
    generalize a / 2^j = b at hb8 hlo hhi ⊢
    by_cases c1 : a < 2*2^j ∨ 6*2^j ≤ a
    · interval_cases b <;> first
        | omega
        | rw [v5t a (by omega) c1, v5t _ (by omega) (by omega)]
    by_cases c2 : a < 3*2^j
    · obtain rfl : b = 2 := by interval_cases b <;> omega
      have e1 := u1 (a - 2*2^j) (by omega)
      rw [show 2*2^j + (a - 2*2^j) = a by omega] at e1
      rw [e1, show 2^j * 2 = 2*2^j by omega]
    by_cases c3 : a < 4*2^j
    · obtain rfl : b = 3 := by interval_cases b <;> omega
      have e1 := u2 (a - 3*2^j) (by omega)
      rw [show 3*2^j + (a - 3*2^j) = a by omega] at e1
      rw [e1, show 2^j * 3 = 3*2^j by omega]
    · interval_cases b <;> first
        | omega
        | rw [v5f a (by omega) (by omega), v5f _ (by omega) (by omega)]
  by_cases cm5 : r = p - 5*2^j
  · subst cm5
    generalize a / 2^j = b at hb8 hlo hhi ⊢
    by_cases c1 : a < 2*2^j ∨ 6*2^j ≤ a
    · interval_cases b <;> first
        | omega
        | rw [vm5t a (by omega) c1, vm5t _ (by omega) (by omega)]
    by_cases c2 : a < 4*2^j
    · interval_cases b <;> first
        | omega
        | rw [vm5f a (by omega) (by omega), vm5f _ (by omega) (by omega)]
    by_cases c3 : a < 5*2^j
    · obtain rfl : b = 4 := by interval_cases b <;> omega
      have e1 := w2 (5*2^j - 1 - a) (by omega)
      rw [show 5*2^j - 1 - (5*2^j - 1 - a) = a by omega] at e1
      have e2 := w2 (2^j - 1) (by omega)
      rw [e1, show 2^j * 4 = 5*2^j - 1 - (2^j - 1) by omega, e2]
    · obtain rfl : b = 5 := by interval_cases b <;> omega
      have e1 := w1 (6*2^j - 1 - a) (by omega)
      rw [show 6*2^j - 1 - (6*2^j - 1 - a) = a by omega] at e1
      have e2 := w1 (2^j - 1) (by omega)
      rw [e1, show 2^j * 5 = 6*2^j - 1 - (2^j - 1) by omega, e2]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hq1 : -6 ≤ q := by
    by_contra hc
    have : (2:ℤ)^j * q ≤ 2^j * (-7) := mul_le_mul_of_nonneg_left (by omega) hgz.le
    linarith
  have hq2 : q ≤ 6 := by
    by_contra hc
    have : (2:ℤ)^j * 7 ≤ 2^j * q := mul_le_mul_of_nonneg_left (by omega) hgz.le
    linarith
  interval_cases q <;> first
    | exact cycle_power_dyadic_middle_island_block_neighbourhood_four_of_outer_full j hj x htight hexact hcover hF p hI r (by linarith) (by linarith) hmod a ha
    | exact (c6 (by linarith)).elim
    | exact (cm6 (by linarith)).elim
    | exact (c5 (by linarith)).elim
    | exact (cm5 (by linarith)).elim

theorem rt1g_seven_uniform (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    (∀ c < 2*2^j, x (p + 7*2^j) (4*2^j + c) = !x (p + 5*2^j) (2*2^j + c)) ∧
    (∀ e < 2^j, x (p + 7*2^j) (4*2^j + e) = x (p + 7*2^j) (4*2^j)) ∧
    (∀ e < 2^j, x (p + 7*2^j) (5*2^j + e) = x (p + 7*2^j) (5*2^j)) := by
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
  have h5 := rt1g_five j hj x htight hexact hcover hF p hI
  obtain ⟨hNM, hNoOF, hno7⟩ := rt1g_gaps j hj x htight hexact hcover hF p hI
  obtain ⟨a1, a2, a3⟩ := rt1g_four_full j hj x htight hexact hcover hF p hI
  obtain ⟨h7, h723⟩ := rt1g_seven j hj x htight hexact hcover hF p hI
  obtain ⟨s1, s2⟩ := rt1g_six_full j hj x htight hexact hcover hF p hI
  obtain ⟨u1, u2⟩ := rt1g_five_uniform j hj x htight hexact hcover hF p hI
  -- no island at p + 8g: its third left neighbour would contain block 5
  have hno8 : (∀ b < 2^(j+3), x (p + 8*2^j) b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) → False := by
    intro h
    obtain ⟨l1, -, -, -⟩ := rt1f_mop_left j hj x htight hexact hcover hF (p + 8*2^j) h
    have h2 := l1 0 (by omega)
    rw [show p + 8*2^j - 3*2^j = p + 5*2^j by ring] at h2
    have h3 := a3 (2*2^j - 1) (by omega)
    rw [show 4*2^j + (2*2^j - 1) = 6*2^j - 1 - 0 by omega] at h3
    rw [h3] at h2; exact Bool.false_ne_true h2
  -- no island rooted strictly between p + 3g and p + 9g
  have hnoI : ∀ R : ℤ, p + 3*2^j < R → R < p + 9*2^j →
      (∀ b < 2^(j+3), x R b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) → False := by
    intro R h1 h2 h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, R = p + 3*2^j + (k:ℤ) := ⟨(R - p - 3*2^j).toNat, by omega⟩
    subst hk
    obtain ⟨hit, hif⟩ := hisl _ h
    have hR0 := hit 0 (by omega) (Or.inl (by omega))
    have hR7 := hit (0 + 7*2^j) (by omega) (Or.inr (Or.inr (by omega)))
    have hRg := hif (2^j) (by omega) (by omega)
    have hR3 := hit (3*2^j) (by omega) (Or.inr (Or.inl (by omega)))
    by_cases c1 : k < 2^j
    · have := hownj (p + 3*2^j) k c1 (h3t k (by omega) (Or.inl (by omega)))
        (h3t (k + 7*2^j) (by omega) (Or.inr (by omega))) 0 _ (by omega) (by omega) hR0 hR7
      omega
    by_cases c2 : k < 2*2^j
    · have := hownj (p + 4*2^j) (k - 2^j) (by omega) (a1 _ (by omega) (Or.inl (by omega)))
        (a1 (k - 2^j + 7*2^j) (by omega) (Or.inr (by omega))) 0 _ (by omega) (by omega) hR0 hR7
      have hk' : k = 2^j := by omega
      subst hk'
      rw [show p + 3*2^j + ((2^j : ℕ):ℤ) = p + 4*2^j by push_cast; ring] at hR3
      rw [a2 _ (by omega) (by omega)] at hR3; exact Bool.false_ne_true hR3
    by_cases c3 : k < 3*2^j
    · have := hownj (p + 5*2^j) (k - 2*2^j) (by omega) (h5 _ (by omega)).1
        (by have := (h5 (k - 2*2^j + 2^j) (by omega)).2
            rwa [show k - 2*2^j + 2^j + 6*2^j = k - 2*2^j + 7*2^j by omega] at this)
        0 _ (by omega) (by omega) hR0 hR7
      have hk' : k = 2*2^j := by omega
      subst hk'
      rw [show p + 3*2^j + ((2*2^j : ℕ):ℤ) = p + 5*2^j by push_cast; ring] at hRg
      rw [(h5 (2^j) (by omega)).1] at hRg; exact Bool.false_ne_true hRg.symm
    by_cases c4 : k < 4*2^j
    · have := hownj (p + 6*2^j) (k - 3*2^j) (by omega) (s1 _ (by omega) (Or.inl (by omega)))
        (s1 (k - 3*2^j + 7*2^j) (by omega) (Or.inr (by omega))) 0 _ (by omega) (by omega) hR0 hR7
      have hk' : k = 3*2^j := by omega
      subst hk'
      rw [show p + 3*2^j + ((3*2^j : ℕ):ℤ) = p + 6*2^j by push_cast; ring] at hR3
      rw [s2 _ (by omega) (by omega)] at hR3; exact Bool.false_ne_true hR3
    by_cases c5 : k < 5*2^j
    · have := hownj (p + 7*2^j) (k - 4*2^j) (by omega) (h7 _ (by omega)).1
        (by have := (h7 (k - 4*2^j + 2^j) (by omega)).2
            rwa [show k - 4*2^j + 2^j + 6*2^j = k - 4*2^j + 7*2^j by omega] at this)
        0 _ (by omega) (by omega) hR0 hR7
      have hk' : k = 4*2^j := by omega
      subst hk'
      rw [show p + 3*2^j + ((4*2^j : ℕ):ℤ) = p + 7*2^j by push_cast; ring] at h
      exact hno7 h
    · obtain ⟨-, hL⟩ := rt1f_three_left j hj x htight hexact hcover hF _ h
      by_cases c6 : k = 5*2^j
      · subst c6
        rw [show p + 3*2^j + ((5*2^j : ℕ):ℤ) = p + 8*2^j by push_cast; ring] at h
        exact hno8 h
      · exact hM (p + 5*2^j) _ (k - 5*2^j) (by omega) (by omega) (by omega) h5 hL
  -- the rank-(j+2) pair with left end p + 7g + c is owned by exactly one of p + 7g and p + 5g
  have hown : ∀ c < 2*2^j, x (p + 7*2^j) (4*2^j + c) = !x (p + 5*2^j) (2*2^j + c) := by
    intro c hc
    have hnot : ¬ (x (p + 5*2^j) (2*2^j + c) = true ∧ x (p + 7*2^j) (4*2^j + c) = true) := by
      rintro ⟨hb, ha⟩
      have hb4 : x (p + 5*2^j) (2*2^j + c + 4*2^j) = true := by
        have := (h5 c hc).2
        rwa [show c + 6*2^j = 2*2^j + c + 4*2^j by omega] at this
      rw [show 4*2^j + c = c + 4*2^j by omega] at ha
      have := hown4 (p + 7*2^j) c (by omega) (h7 c hc).1 ha (2*2^j + c) (p + 5*2^j) (by omega)
        (by push_cast; omega) hb hb4
      omega
    have hex : x (p + 5*2^j) (2*2^j + c) = true ∨ x (p + 7*2^j) (4*2^j + c) = true := by
      obtain ⟨a, ha, ha0, ha1⟩ := hcover (4*2^j) (by omega) (by omega) (p + 7*2^j + (c:ℤ))
      have hmo : ∃ e, 2*2^j ≤ e ∧ e < 6*2^j ∧ x (p + 7*2^j + (c:ℤ) - (a:ℤ)) e = true := by
        by_cases h : 2*2^j ≤ a
        · exact ⟨a, h, by omega, ha0⟩
        · exact ⟨a + 4*2^j, by omega, by omega, ha1⟩
      obtain ⟨e, he1, he2, hxe⟩ := hmo
      by_cases k1 : a = 2*2^j + c
      · left
        subst k1
        rw [show p + 7*2^j + (c:ℤ) - ((2*2^j + c : ℕ):ℤ) = p + 5*2^j by push_cast; ring] at ha0
        exact ha0
      by_cases k2 : a = c
      · right
        subst k2
        rw [add_sub_cancel_right] at ha1
        rw [show 4*2^j + a = a + 4*2^j by omega]; exact ha1
      exfalso
      by_cases k3 : 2*2^j + c < a
      · exact hNM _ e (by omega) (by omega) he1 he2 hxe
      rcases hF _ e (by omega) (by omega) hxe with h | h
      · have h' := hOF _ h
        by_cases k4 : c < a
        · exact hNoOF _ (by omega) (by omega) h'
        · exact hM (p + 7*2^j) _ (c - a) (by omega) (by omega) (by omega) h7 h'
      · exact hnoI _ (by omega) (by omega) h
    rcases hex with hb | ha
    · have ha' : x (p + 7*2^j) (4*2^j + c) = false := by
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hnot ⟨hb, h⟩
      rw [hb, ha']; rfl
    · have hb' : x (p + 5*2^j) (2*2^j + c) = false := by
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hnot ⟨h, ha⟩
      rw [hb', ha]; rfl
  refine ⟨hown, ?_, ?_⟩
  · intro e he
    have h0 := hown 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [hown e (by omega), h0, u1 e he]
  · intro e he
    have h1 := hown (2^j + e) (by omega)
    have h0 := hown (2^j) (by omega)
    rw [show 4*2^j + (2^j + e) = 5*2^j + e by omega, show 2*2^j + (2^j + e) = 3*2^j + e by omega] at h1
    rw [show 4*2^j + 2^j = 5*2^j by omega, show 2*2^j + 2^j = 3*2^j by omega] at h0
    rw [h1, h0, u2 e he]

theorem rt1g_seven_block (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ a < 2^(j+3), x (p + 7*2^j) a = x (p + 7*2^j) (2^j * (a / 2^j)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨h7, h723⟩ := rt1g_seven j hj x htight hexact hcover hF p hI
  obtain ⟨-, q1, q2⟩ := rt1g_seven_uniform j hj x htight hexact hcover hF p hI
  have v7t : ∀ a < 8*2^j, (a < 4*2^j ∨ 6*2^j ≤ a) → x (p + 7*2^j) a = true := by
    intro a ha hor
    by_cases c1 : a < 2*2^j
    · exact (h7 a c1).1
    by_cases c2 : a < 4*2^j
    · have := h723 (a - 2*2^j) (by omega)
      rwa [show 2*2^j + (a - 2*2^j) = a by omega] at this
    · have := (h7 (a - 6*2^j) (by omega)).2
      rwa [show a - 6*2^j + 6*2^j = a by omega] at this
  intro a ha
  have hb8 : a / 2^j < 8 := by
    rw [Nat.div_lt_iff_lt_mul hgpos]; omega
  have hlo : 2^j * (a / 2^j) ≤ a := Nat.mul_div_le a _
  have hhi : a < 2^j * (a / 2^j) + 2^j := by
    have := Nat.lt_mul_div_succ a hgpos
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  generalize a / 2^j = b at hb8 hlo hhi ⊢
  by_cases c1 : a < 4*2^j ∨ 6*2^j ≤ a
  · interval_cases b <;> first
      | omega
      | rw [v7t a (by omega) c1, v7t _ (by omega) (by omega)]
  by_cases c2 : a < 5*2^j
  · obtain rfl : b = 4 := by interval_cases b <;> omega
    have e1 := q1 (a - 4*2^j) (by omega)
    rw [show 4*2^j + (a - 4*2^j) = a by omega] at e1
    rw [e1, show 2^j * 4 = 4*2^j by omega]
  · obtain rfl : b = 5 := by interval_cases b <;> omega
    have e1 := q2 (a - 5*2^j) (by omega)
    rw [show 5*2^j + (a - 5*2^j) = a by omega] at e1
    rw [e1, show 2^j * 5 = 5*2^j by omega]

theorem rt1g_seven_block_left (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ a < 2^(j+3), x (p - 7*2^j) a = x (p - 7*2^j) (2^j * (a / 2^j)) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  obtain ⟨r1, r2, r3⟩ := rt1f_reflect (j+3) x (2*p) htight hexact hcover
  obtain ⟨rF, rI⟩ := rt1f_reflect_island j x (2*p) hF
  have e0 : 2*p - p = p := by ring
  have e7 : 2*p - (p + 7*2^j) = p - 7*2^j := by ring
  have hI' : ∀ b < 2^(j+3), x (2*p - p) (2^(j+3) - 1 - b) =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
    rw [e0]; exact rI p hI
  have h := rt1g_seven_block j hj (fun r a => x (2*p - r) (2^(j+3) - 1 - a)) r1 r2 r3 rF p hI'
  have hdiv : ∀ a b : ℕ, b < 8 → 2^j * b ≤ a → a < 2^j * b + 2^j →
      (2^(j+3) - 1 - a) / 2^j = 7 - b := by
    intro a b hb h1 h2
    apply Nat.div_eq_of_lt_le
    · interval_cases b <;> omega
    · interval_cases b <;> omega
  intro a ha
  have hb8 : a / 2^j < 8 := by
    rw [Nat.div_lt_iff_lt_mul hgpos]; omega
  have hlo : 2^j * (a / 2^j) ≤ a := Nat.mul_div_le a _
  have hhi : a < 2^j * (a / 2^j) + 2^j := by
    have := Nat.lt_mul_div_succ a hgpos
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have h1 := h (2^(j+3) - 1 - a) (by omega)
  have h2 := h (2^(j+3) - 1 - 2^j * (a / 2^j)) (by omega)
  simp only [e7] at h1 h2
  rw [hdiv a (a / 2^j) hb8 hlo hhi, show 2^(j+3) - 1 - (2^(j+3) - 1 - a) = a by omega] at h1
  rw [hdiv (2^j * (a / 2^j)) (a / 2^j) hb8 le_rfl (by omega),
    show 2^(j+3) - 1 - (2^(j+3) - 1 - 2^j * (a / 2^j)) = 2^j * (a / 2^j) by omega] at h2
  rw [h1, h2]

theorem cycle_power_dyadic_middle_island_block_neighbourhood_seven_of_outer_full (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
      ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j)) := by
  have hgz : (0:ℤ) < 2^j := by positivity
  intro r hr1 hr2 hmod a ha
  by_cases c7 : r = p + 7*2^j
  · subst c7
    exact rt1g_seven_block j hj x htight hexact hcover hF p hI a ha
  by_cases cm7 : r = p - 7*2^j
  · subst cm7
    exact rt1g_seven_block_left j hj x htight hexact hcover hF p hI a ha
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hq1 : -7 ≤ q := by
    by_contra hc
    have : (2:ℤ)^j * q ≤ 2^j * (-8) := mul_le_mul_of_nonneg_left (by omega) hgz.le
    linarith
  have hq2 : q ≤ 7 := by
    by_contra hc
    have : (2:ℤ)^j * 8 ≤ 2^j * q := mul_le_mul_of_nonneg_left (by omega) hgz.le
    linarith
  interval_cases q <;> first
    | exact rt1g_uniform6 j hj x htight hexact hcover hF p hI r (by linarith) (by linarith) hmod a ha
    | exact (c7 (by linarith)).elim
    | exact (cm7 (by linarith)).elim
