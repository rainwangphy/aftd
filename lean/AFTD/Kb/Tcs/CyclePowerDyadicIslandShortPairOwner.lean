import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicIslandNeighbourOwners
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_island_short_pair_owner

Topic: combinatorics   Node: e1921708d216

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let g = 2^j. In a model of width 8g assume every class meeting the middle half has full outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g). Suppose the class rooted at p is the island. For any a ≤ 4g, the class at p+3g−a can contain both p+3g and p+7g−1 only if a = 0.
-/

theorem cycle_power_dyadic_island_short_pair_owner (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (a : ℕ) (ha : a ≤ 4*g)
    (h1 : x (p+3*g-a) a = true)
    (h2 : x (p+3*g-a) (a+4*g-1) = true) : a = 0 := by
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  have I3 := hI (3*g) (by omega)
  have I7 := hI (7*g) (by omega)
  simp only [← he,decide_eq_true (show 3*g ≤ 3*g by omega),decide_eq_true (show 3*g < 5*g by omega),
    decide_eq_true (show 7*g ≤ 7*g by omega),Bool.and_true,Bool.or_true,Bool.true_or] at I3 I7
  obtain ⟨A,B,C,_,_⟩ := cycle_power_dyadic_island_neighbour_owners j x htight hexact hcover hF p hI g he
  by_cases h : a=4*g
  · rw [show p+3*(g:ℤ)-a=p-g by omega,h] at h1
    exact absurd h1 (by simp [A])
  by_cases hb : 2*g ≤ a
  · have y := (cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega)
      (by omega) _ (htight _) a (by omega)).2 (by change 2^(j+1) ≤ _; omega) h1
    have eq := rt1h_own (j+3) x hexact (j+2) (by omega) (p+3*g-a) p a _ (3*g) (7*g)
      (by omega) (by omega) rfl (by omega) (by omega) h1 y I3 I7
    rw [show p+3*(g:ℤ)-a=p by omega,show a+4*g-1=7*g-1 by omega] at h2
    have z := hI (7*g-1) (by omega)
    simp only [← he,decide_eq_false (show ¬7*g-1<g by omega),
      decide_eq_false (show ¬7*g-1<5*g by omega),decide_eq_false (show ¬7*g≤7*g-1 by omega),
      Bool.and_false,Bool.or_false] at z
    exact absurd h2 (by simp [z])
  by_contra! hm
  have h3 : x (p+3*g) 0 = true ∧ x (p+3*g) (6*g) = true := by
    have e := cycle_power_dyadic_exact_endpoints (j+3) (by omega) x hexact (p+3*g)
    exact ⟨e.1,C⟩
  have hF3 := hF (p+3*g) (2*g) (by omega) (by omega) B
  have D : x (p+3*g) (7*g) = true := by
    rcases hF3 with H|H
    · have h := (H g (by omega)).2
      rwa [show g+3*2^(j+1)=7*g by omega] at h
    · have h := H (7*g) (by omega)
      simpa [← he] using h
  rcases hF _ _ (by omega) (by omega) h2 with F|I
  · have h := (F a (by omega)).2
    have := rt1h_own (j+3) x hexact (j+1) (by omega) (p+3*g-a) (p+3*g) a
      (a+3*2^(j+1)) 0 (6*g) (by omega) (by omega) (by omega) (by omega)
      (by omega) h1 h h3.1 C
    omega
  · have y := I a (by omega)
    rw [← he,h1] at y
    have lt : a < g := by
      by_contra! ht
      simp [show ¬ a < g by omega,show ¬ 3*g ≤ a by omega,show ¬7*g ≤ a by omega] at y
    have w := I (a+7*g) (by omega)
    simp only [← he,decide_eq_true (show 7*g ≤ a+7*g by omega),Bool.or_true] at w
    have := rt1h_own (j+3) x hexact j (by omega) (p+3*g-a) (p+3*g) a (a+7*g) 0 (7*g)
      (by omega) (by omega) (by omega) (by omega) (by omega) h1 w h3.1 D
    omega
