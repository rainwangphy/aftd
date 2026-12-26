import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseIntervalOfUniformPrefix
import AFTD.Kb.Tcs.PrefixTwoSparseDistinctMagnitudes
import AFTD.Kb.Tcs.PrefixTwoSparseGeometricImageSum
import AFTD.Kb.Tcs.PrefixTwoSparseControlledSigning

/-!
# prefix_two_sparse_normalized_powers_of_two

Topic: combinatorics   Node: db10e3b8b6e7

Provenance: original. Related work: OP-4561, IN-2865. The prefix problem in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf and arXiv:2202.02217 section 4. The equal-value pairing from the unit case is applied separately to each magnitude at each coordinate, then combined with the controlled signing reduction.

For all natural d,n, let v be a sequence of n real vectors in dimension d. Assume that every vector has sum of absolute entries at most one and at most two nonzero coordinates, and that every nonzero magnitude is a power of one half with a nonnegative integer exponent. Then there exist signs in {1,−1} for the vectors such that every signed prefix sum has each coordinate bounded by three in absolute value.
-/

open Finset

theorem prefix_two_sparse_normalized_powers_of_two {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hn : ∀ t, ∑ i, |v t i| ≤ 1)
    (hw : ∀ t i, v t i = 0 ∨ ∃ j : ℕ, |v t i| = (1/2:ℝ)^j)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ 3 := by
  classical
  let u (t : Fin n) (i : Fin d) := if |v t i| = 1 then (0:ℝ) else 2 * v t i
  have hu (t i) (h : v t i = 0) : u t i = 0 := by simp [u,h]
  have su (t) : (univ.filter (fun i => u t i ≠ 0)).card ≤ 2 := by
    refine (card_le_card ?_).trans (hs t)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 (hu t i h)⟩
  have du (t i) : u t i = 0 ∨ ∃ j : ℕ, |u t i| = (1/2:ℝ)^j := by
    by_cases h : |v t i| = 1
    · exact .inl (by simp [u,h])
    rcases hw t i with e|⟨j,e⟩
    · exact .inl (hu t i e)
    cases j with
    | zero => exact False.elim (h (by simpa using e))
    | succ j =>
      right
      refine ⟨j,?_⟩
      unfold u
      rw [if_neg h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),e,pow_succ]
      ring
  obtain ⟨b,eb,nb,bb⟩ := prefix_two_sparse_distinct_magnitudes u su
  let a (t : Fin n) (i : Fin d) := if |v t i| = 1 then (-1:ℝ) else b t i / 2
  have ea (t i) : |a t i| = |v t i| := by
    by_cases h : |v t i| = 1
    · simp [a,h]
    unfold a
    rw [if_neg h,abs_div,eb]
    unfold u
    rw [if_neg h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have le (t i) : a t i ≤ b t i / 2 := by
    by_cases h : |v t i| = 1
    · have z := eb t i
      simp [u,h] at z
      simp [a,h,z]
    exact le_of_eq (if_neg h)
  have nv (t i) (h : a t i < 0) : 0 < |v t i| := by
    rw [← ea]
    exact abs_pos.mpr h.ne
  have pair (t i j) (e : i ≠ j) (h : a t j < 0) : |v t i| ≠ 1 := by
    have lo : |v t i| + |v t j| ≤ ∑ k, |v t k| := by
      have x := sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset (Fin d))) (t := univ)
        (f := fun k => |v t k|) (subset_univ _) (fun _ _ _ => abs_nonneg _)
      simpa [e] using x
    linarith [nv t j h,hn t]
  have ev (t i) : |v t i| ≤ 1 :=
    (single_le_sum (f := fun j => |v t j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans (hn t)
  rw [show (3:ℝ) = 1 + 2 by norm_num]
  refine prefix_two_sparse_controlled_signing v a ev ea ?_ 2 ?_
  · intro t i j hi hj
    by_contra e
    have x := pair t i j e hj
    have y := pair t j i (Ne.symm e) hi
    simp only [a,if_neg x,if_neg y] at hi hj
    exact e (nb _ _ _ (by linarith) (by linarith))
  intro l r i
  have hp (k : ℕ) : |∑ t : Fin n, if t.val < k then b t i else 0| ≤ 2 :=
    (bb k i).trans (prefix_two_sparse_geometric_image_sum u du i)
  refine (sum_le_sum (fun t _ => le t i)).trans ?_
  rw [← sum_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2 ((le_abs_self _).trans
    ((prefix_two_sparse_interval_of_uniform_prefix (b · i) 2 hp l r).trans (by norm_num)))
