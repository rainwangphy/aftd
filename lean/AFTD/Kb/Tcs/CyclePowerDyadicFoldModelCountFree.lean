import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicFoldModel
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_dyadic_fold_model_count_free

Topic: combinatorics   Node: dc5c1c073146

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-05) as a split of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner by induction on the exponent through the fold; not a claim of the paper.

Lemma (fold without the vertex count). Let t ≥ 1 and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent t+1 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for every i < t+1 and vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+2^t+1-2^i); covered: for every 1 ≤ d < 2^t+1 and v some a < 2^t+1-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then the fold y p a = x p a || x p (a + 2^t) is again tight, exactly dyadically covered (for every i < t) and fully covered (every 1 ≤ d < 2^t), at exponent t.
-/

theorem cycle_power_dyadic_fold_model_count_free (t : ℕ) (ht : 1 ≤ t) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (t+1) (x p) =
      (Finset.range (2^(t+1))).sum (fun a => (x p a).toNat))
    (hexact : ∀ j < t+1, ∀ v : ℤ, (Finset.range (2^j)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^j)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(t+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(t+1)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true) :
    let y : ℤ → ℕ → Bool := fun p a => x p a || x p (a + 2^t)
    (∀ p, cycle_power_dyadic_class_weight t (y p) =
      (Finset.range (2^t)).sum (fun a => (y p a).toNat)) ∧
    (∀ j < t, ∀ v : ℤ, (Finset.range (2^j)).sum (fun a =>
      (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^t-2^j)).toNat) = 1) ∧
    (∀ d : ℕ, 1 ≤ d → d < 2^t → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^t-d ∧ y (v-(a : ℤ)) a = true ∧
        y (v-(a : ℤ)) (a+d) = true) := by
  intro y
  have hs : (2:ℕ)^(t+1) = 2^t + 2^t := by rw [pow_succ, mul_two]
  refine ⟨fun p => cycle_power_dyadic_fold_tight t ht (x p) (htight p), ?_, ?_⟩
  · intro j hj v
    rw [← hexact j (by omega) v]
    refine Finset.sum_congr rfl fun a ha => ?_
    show (((x (v-(a:ℤ)) a || x (v-(a:ℤ)) (a+2^t)) &&
      (x (v-(a:ℤ)) (a+2^t-2^j) || x (v-(a:ℤ)) (a+2^t-2^j+2^t))).toNat) = _
    rw [cycle_power_dyadic_fold_pair t ht (x (v-(a:ℤ))) (htight _) j a hj (Finset.mem_range.mp ha)]
  · intro d hd1 hd2 v
    obtain ⟨a, ha, h1, h2⟩ := hcover (d + 2^t) (by omega) (by omega) v
    refine ⟨a, by omega, ?_, ?_⟩
    · simp [y, h1]
    · have e : a + (d + 2^t) = a + d + 2^t := by ring
      rw [e] at h2
      simp [y, h2]
