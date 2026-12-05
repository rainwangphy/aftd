import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicFoldModelCountFree
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_fold_induction

Topic: combinatorics   Node: 09d3fa85de12

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-05) as a split of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner by induction on the exponent through the fold; not a claim of the paper.

Conditional lemma (leaf 1 by induction on the exponent). For j ≥ 0 write OF/IS for: the class x p contains [0, 2^(j+1)) and [3·2^(j+1), 2^(j+3)) completely / equals the island [0, 2^j) ∪ [3·2^j, 5·2^j) ∪ [7·2^j, 2^(j+3)) on [0, 2^(j+3)). Assume (hinner) for every j and every a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for every i < j+3 and vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+2^j+3-2^i); covered: for every 1 ≤ d < 2^j+3 and v some a < 2^j+3-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis), every class with an offset in [3·2^j, 5·2^j) is OF or IS; (hbase) at exponent 3, every such model with that inner property has every class with an offset in [2, 6) OF or IS; (hstep) for every j, every such model at exponent j+4 with the inner property at j+1 whose fold y p a = x p a || x p (a + 2^(j+3)) has the outer-fullness-or-island property at j for offsets in [2^(j+1), 3·2^(j+1)) has that property at j+1 for offsets in [2^(j+2), 3·2^(j+2)). Then for every j and every such model at exponent j+3, every class with an offset in [2^(j+1), 3·2^(j+1)) is OF or IS.
-/

theorem cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_fold_induction
    (hinner : ∀ (j : ℕ) (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 3*2^(j) ≤ a → a < 5*2^(j) → x p a = true →
        (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
        (∀ b < 2^(j+3), x p b = (decide (b < 2^(j)) ||
          (decide (3*2^(j) ≤ b) && decide (b < 5*2^(j))) || decide (7*2^(j) ≤ b)))))
    (hbase : ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (3) (x p) =
        (Finset.range (2^(3))).sum (fun a => (x p a).toNat)) →
      (∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 3*2^(0) ≤ a → a < 5*2^(0) → x p a = true →
        (∀ i < 2^(0+1), x p i = true ∧ x p (i + 3*2^(0+1)) = true) ∨
        (∀ b < 2^(0+3), x p b = (decide (b < 2^(0)) ||
          (decide (3*2^(0) ≤ b) && decide (b < 5*2^(0))) || decide (7*2^(0) ≤ b)))) →
      (∀ (p : ℤ) (a : ℕ), 2^(0+1) ≤ a → a < 3*2^(0+1) → x p a = true →
        (∀ i < 2^(0+1), x p i = true ∧ x p (i + 3*2^(0+1)) = true) ∨
        (∀ b < 2^(0+3), x p b = (decide (b < 2^(0)) ||
          (decide (3*2^(0) ≤ b) && decide (b < 5*2^(0))) || decide (7*2^(0) ≤ b)))))
    (hstep : ∀ (j : ℕ) (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
        (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
        (∀ i < 2^(j+1+1), x p i = true ∧ x p (i + 3*2^(j+1+1)) = true) ∨
        (∀ b < 2^(j+1+3), x p b = (decide (b < 2^(j+1)) ||
          (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b)))) →
      (∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → (x p a || x p (a + 2^(j+3))) = true →
        (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧ (x p (i + 3*2^(j+1)) || x p ((i + 3*2^(j+1)) + 2^(j+3))) = true) ∨
        (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^(j)) ||
          (decide (3*2^(j) ≤ b) && decide (b < 5*2^(j))) || decide (7*2^(j) ≤ b)))) →
      (∀ (p : ℤ) (a : ℕ), 2^(j+1+1) ≤ a → a < 3*2^(j+1+1) → x p a = true →
        (∀ i < 2^(j+1+1), x p i = true ∧ x p (i + 3*2^(j+1+1)) = true) ∨
        (∀ b < 2^(j+1+3), x p b = (decide (b < 2^(j+1)) ||
          (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))) :
    ∀ (j : ℕ) (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
      (∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) → x p a = true →
        (∀ i < 2^(j+1), x p i = true ∧ x p (i + 3*2^(j+1)) = true) ∨
        (∀ b < 2^(j+3), x p b = (decide (b < 2^(j)) ||
          (decide (3*2^(j) ≤ b) && decide (b < 5*2^(j))) || decide (7*2^(j) ≤ b)))) := by
  intro j
  induction j with
  | zero => intro x h1 h2 h3; exact hbase x h1 h2 h3 (hinner 0 x h1 h2 h3)
  | succ j ih =>
    intro x h1 h2 h3
    have e4 : j + 1 + 3 = j + 4 := by ring
    rw [e4] at h1 h2 h3
    obtain ⟨y1, y2, y3⟩ := cycle_power_dyadic_fold_model_count_free (j+3) (by omega) x h1 h2 h3
    have hy := ih (fun p a => x p a || x p (a + 2^(j+3))) y1 y2 y3
    have hi := hinner (j+1) x (by rw [e4]; exact h1) (by rw [e4]; exact h2) (by rw [e4]; exact h3)
    exact hstep j x h1 h2 h3 hi hy
