import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerThreeIslandNeighbourOwners
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodSevenOfOuterFull

/-!
# cycle_power_dyadic_island_neighbour_owners

Topic: combinatorics   Node: 76d80296b93c

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let g = 2^j. In a model of width 8g assume every class meeting the middle half has full outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g). Suppose the class rooted at p is the island. The class at p−g lacks offset 4g. Those at p+3g and p+7g each contain offsets 2g and 6g.
-/

theorem cycle_power_dyadic_island_neighbour_owners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), x p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))
    (g : ℕ) (he : g = 2^j) :
    x (p-(g:ℤ)) (4*g) = false ∧
      x (p+3*g) (2*g) = true ∧ x (p+3*g) (6*g) = true ∧
      x (p+7*g) (2*g) = true ∧ x (p+7*g) (6*g) = true := by
  by_cases hj : j=0
  · subst j
    subst g
    simpa using cycle_power_three_island_neighbour_owners x htight hexact hcover p hI
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  have A := (rt1f_mop_left j (by omega) x htight hexact hcover hF p hI).2.2.1 (2*g-1) (by omega)
  have B := (rt1f_mop j (by omega) x htight hexact hcover hF p hI).1 0 (by omega)
  have C := (rt1f_three j (by omega) x htight hexact hcover hF p hI).2 0 (by omega)
  obtain ⟨D,E⟩ := rt1g_seven j (by omega) x htight hexact hcover hF p hI
  have F := D 0 (by omega)
  have H := E 0 (by omega)
  simp only [ec,← he,zero_add,add_zero] at A B C F H
  rw [show 6*g-1-(2*g-1)=4*g by omega] at A
  exact ⟨A,B,C.2,H,F.2⟩
