import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionModel
import AFTD.Kb.Tcs.CyclePowerThreeMiddleOffsetOuterFullOrIsland
import AFTD.Kb.Tcs.CyclePowerDyadicIslandCannotLift
import AFTD.Kb.Tcs.CyclePowerDyadicProjectionTopParent

/-!
# cycle_power_dyadic_outer_projection_middle_full

Topic: combinatorics   Node: 185b8026c6d1

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let G = 2^j. Assume at exponent n+3 for all n ≥ 1 with n+1 = j that every class meeting the middle half in every such model has full outer quarters or is the island consisting of the two outer eighths and the central quarter. For j ≥ 1 project a model of width 8G onto its first and last 2G positions. Every class meeting the middle half of this projection contains every original offset in [0,G) and [7G,8G).
-/

theorem cycle_power_dyadic_outer_projection_middle_full (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (hj : 1 ≤ j) (p : ℤ) (a : ℕ) (ha : 2^j ≤ a) (ha' : a < 3*2^j)
    (h : cycle_power_dyadic_outer_projection (j+3) (j+1) (x p) a = true) :
    ∀ c < 2^j, x p c = true ∧ x p (c+7*2^j) = true := by
  obtain ⟨n,rfl⟩ : ∃ n, j=n+1 := ⟨j-1,by omega⟩
  let y := fun q => cycle_power_dyadic_outer_projection (n+4) (n+2) (x q)
  obtain ⟨yt,ye,yc⟩ := cycle_power_dyadic_outer_projection_model (n+3) (n+2)
    (by omega) x htight hexact hcover
  have F : ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
      (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
      (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))) := by
    by_cases sm : n=0
    · subst n
      exact cycle_power_three_middle_offset_outer_full_or_island y yt ye yc
    exact ih n (by omega) rfl y yt ye yc
  rcases F p a ha ha' h with ft|isl
  · have e2 : (2:ℕ)^(n+2)=2*2^(n+1) := by ring
    have e4 : (2:ℕ)^(n+4)=8*2^(n+1) := by ring
    have e3 : (2:ℕ)^(n+2+1)=4*2^(n+1) := by ring
    intro c hc
    have f := ft c hc
    simp only [y,cycle_power_dyadic_outer_projection,if_pos (show c < 2^(n+2) by omega),
      if_neg (show ¬ c+3*2^(n+1)<2^(n+2) by omega),
      show (c+3*2^(n+1)+2^(n+4)-2^(n+2+1):ℕ)=c+7*2^(n+1) by rw [e4,e3]; omega] at f
    exact f
  · exfalso
    exact cycle_power_dyadic_island_cannot_lift n x htight hexact hcover y yt ye yc F p isl (2^n) rfl
      (cycle_power_dyadic_projection_top_parent n x htight hexact hcover (2^n) rfl)
