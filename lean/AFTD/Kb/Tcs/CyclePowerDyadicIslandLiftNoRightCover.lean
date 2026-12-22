import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicIslandLiftTwoOwners
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicIslandNinthVertex
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_island_lift_no_right_cover

Topic: combinatorics   Node: 10d1475b3c9b

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let g = 2^j. In a model of width 8g assume every class meeting the middle half has full outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g). Suppose the class rooted at p is the island. Suppose there is also a model of width 16g whose selected offsets at every root map to selected offsets in the first model by reduction modulo 8g. In the larger model no class with root at or to the right of p covers (p+7g−1,p+9g).
-/

theorem cycle_power_dyadic_island_lift_no_right_cover (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (y : ℤ → ℕ → Bool)
    (yt : ∀ p, cycle_power_dyadic_class_weight (j+3) (y p) =
      (Finset.range (2^(j+3))).sum (fun a => (y p a).toNat))
    (ye : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (yc : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true)
    (hF : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → y p a = true →
      (∀ i < 2^(j+1), y p i = true ∧ y p (i + 3*2^(j+1)) = true) ∨
      (∀ b < 2^(j+3), y p b = (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (hI : ∀ b < 2^(j+3), y p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))
    (g : ℕ) (he : g = 2^j)
    (lift : ∀ (r : ℤ) (a : ℕ), a < 8*g → (x r a = true ∨ x r (a+8*g) = true) → y r a = true)
    (a : ℕ) (ha : a < 7*g)
    (u : x (p+7*g-1-a) a = true)
    (v : x (p+7*g-1-a) (a+2*g+1) = true) : False := by
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  have eD : (2:ℕ)^(j+4)=16*g := by rw [he]; ring
  obtain ⟨A,B,C,D⟩ := cycle_power_dyadic_island_lift_two_owners j x htight hexact hcover
    y yt ye yc hF p hI g he lift
  by_cases h : 4*g ≤ a
  · have w := (cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega)
      (by omega) _ (htight _) a (by omega)).2 (by change 2^(j+2) ≤ a; omega) u
    have := rt1h_own (j+4) x hexact (j+3) (by omega) (p+7*g-1-a) (p+3*g) a _ (4*g-1) (12*g-1)
      (by omega) (by omega) rfl (by omega) (by omega) u w A B
    omega
  have h9 : y (p+9*g-((a+2*g+1:ℕ):ℤ)) (a+2*g+1) = true := by
    rw [show p+9*(g:ℤ)-((a+2*g+1:ℕ):ℤ)=p+7*g-1-a by omega]
    exact lift _ _ (by omega) (Or.inl v)
  have := cycle_power_dyadic_island_ninth_vertex j y yt ye yc hF p hI g he (a+2*g+1) (by omega) (by omega) h9
  have w := (cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega)
    (by omega) _ (htight _) (a+2*g+1) (by omega)).2 (by change 2^(j+2) ≤ _; omega) v
  have := rt1h_own (j+4) x hexact (j+3) (by omega) (p+7*g-1-a) (p+7*g) (a+2*g+1) _ (2*g) (10*g)
    (by omega) (by omega) rfl (by omega) (by omega) v w C D
  omega
