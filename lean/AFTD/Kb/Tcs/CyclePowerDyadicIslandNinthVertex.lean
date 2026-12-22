import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicIslandNeighbourOwners
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_island_ninth_vertex

Topic: combinatorics   Node: 30c8fc3c8007

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let g = 2^j. In a model of width 8g assume every class meeting the middle half has full outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g). Suppose the class rooted at p is the island. If a class contains p+9g at offset a in [2g,6g], then a equals 2g or 6g.
-/

theorem cycle_power_dyadic_island_ninth_vertex (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (g : ℕ) (he : g = 2^j)
    (a : ℕ) (ha : 2*g ≤ a) (ha' : a ≤ 6*g)
    (h : x (p+9*g-a) a = true) : a = 2*g ∨ a = 6*g := by
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  obtain ⟨_,B,C,D,E⟩ := cycle_power_dyadic_island_neighbour_owners j x htight hexact hcover hF p hI g he
  by_cases k : a < 4*g
  · have w := (cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega)
      (by omega) _ (htight _) a (by omega)).2 (by change 2^(j+1) ≤ _; omega) h
    have := rt1h_own (j+3) x hexact (j+2) (by omega) _ (p+7*g) a _ (2*g) (6*g)
      (by omega) (by omega) rfl (by omega) (by omega) h w D E
    omega
  by_cases k' : a < 6*g
  · have w := (cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega)
      (by omega) _ (htight (p+9*g-a)) (a-4*g) (by omega)).1
      (by change _ < 2^(j+1); omega) (by rwa [show a-4*g+2^(j+3)-2^(j+2)=a by omega])
    have := rt1h_own (j+3) x hexact (j+2) (by omega) (p+9*g-a) (p+3*g) (a-4*g) a (2*g) (6*g)
      (by omega) (by omega) (by omega) (by omega) (by omega) w h B C
    omega
  omega
