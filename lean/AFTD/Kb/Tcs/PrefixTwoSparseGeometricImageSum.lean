import AFTD.Prelude

/-!
# prefix_two_sparse_geometric_image_sum

Topic: combinatorics   Node: 03c0eea8fc90

Provenance: helper lemma. OP-4561, IN-2865. The prefix problem in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf and arXiv:2202.02217 section 4. The equal-value pairing from the unit case is applied separately to each magnitude at each coordinate, then combined with the controlled signing reduction.

For a sequence of n real vectors in dimension d whose entry magnitudes are zero or powers of one half with natural exponents, the sum of the distinct magnitudes appearing at any fixed coordinate is at most two.
-/

open Finset

theorem prefix_two_sparse_geometric_image_sum {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hw : ∀ t i, v t i = 0 ∨ ∃ j : ℕ, |v t i| = (1/2:ℝ)^j) (i : Fin d) :
    (∑ w ∈ Finset.univ.image (fun t => |v t i|), w) ≤ 2 := by
  classical
  let f := fun j : ℕ => (1/2:ℝ)^j
  let S := univ.image (fun t => |v t i|)
  have ht (t) : ∃ j, v t i = 0 ∨ |v t i| = f j := by
    rcases hw t i with e|⟨j,e⟩
    · exact ⟨0,.inl e⟩
    · exact ⟨j,.inr e⟩
  choose p hp using ht
  let m := univ.sup p + 1
  have sub : S.erase 0 ⊆ (range m).image f := by
    intro w hw
    obtain ⟨hne,h⟩ := mem_erase.mp hw
    obtain ⟨t,ht,e⟩ := mem_image.mp h
    refine mem_image.mpr ⟨p t,mem_range.mpr (Nat.lt_succ_of_le (le_sup ht)),?_⟩
    rcases hp t with l|l
    · exact (hne (by rw [← e,l,abs_zero])).elim
    exact l.symm.trans e
  have pos (j) : 0 ≤ f j := by unfold f; positivity
  have sm : (∑ x ∈ S.erase 0, x) = ∑ x ∈ S, x := by
    by_cases h : (0:ℝ) ∈ S
    · simpa using sum_erase_add _ (fun x : ℝ => x) h
    rw [erase_eq_of_notMem h]
  change (∑ x ∈ S, x) ≤ 2
  rw [← sm]
  refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans ?_
  · intro w hw _
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact pos j
  rw [sum_image (show Set.InjOn f ↑(range m) from
    (pow_right_strictAnti₀ (show (0:ℝ) < 1/2 by norm_num) (by norm_num)).injective.injOn)]
  have a := geom_sum_mul_of_le_one (show (1/2:ℝ) ≤ 1 by norm_num) m
  unfold f at pos ⊢
  linarith [pos m]
