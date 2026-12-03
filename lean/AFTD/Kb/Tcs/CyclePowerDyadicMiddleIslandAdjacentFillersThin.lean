import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandAdjacentRoots

/-!
# cycle_power_dyadic_middle_island_adjacent_fillers_thin

Topic: combinatorics   Node: dc70eb690521

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-03); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose the class rooted at p is the island [0, g) ∪ [3g, 5g) ∪ [7g, D). Suppose also that every class of the model that contains an offset in the middle half [D/4, 3D/4) contains both outer quarters [0, D/4) and [3D/4, D) completely or is exactly the island shape. Then for 0 < s < g the classes rooted at p + s and at p - s contain no offset in the middle half [2g, 6g): the roots strictly within g of an island root lie inside the outer quarters.
-/

theorem cycle_power_dyadic_middle_island_adjacent_fillers_thin (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
  obtain ⟨hA1, hA3, -, -, -, -⟩ := cycle_power_dyadic_middle_island_adjacent_roots j hj x htight hexact hcover p hI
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
