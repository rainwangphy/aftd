import AFTD.Prelude

/-!
# fixed_core_triangular_weight_recovery

Topic: graphs   Node: b0dab5aa4136

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

A finite system of natural observation counts with positive diagonal and coefficients supported strictly above a rank off the diagonal uniquely determines its nonnegative unknown weights.
-/

open Finset in
theorem fixed_core_triangular_weight_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rank : ι → ℕ) (K : ι → ι → ℕ) (w w' : ι → ℕ)
    (hdiag : ∀ i, 0 < K i i) (htri : ∀ i j, i ≠ j → K i j ≠ 0 → rank i < rank j)
    (he : ∀ i, ∑ j, K i j * w j = ∑ j, K i j * w' j) : w = w' := by
  classical
  by_contra hne
  have hbad : (univ.filter fun i => w i ≠ w' i).Nonempty := by
    by_contra! h
    apply hne
    funext i
    by_contra hi
    have hm : i ∈ (univ.filter fun j => w j ≠ w' j) := by simp [hi]
    rw [h] at hm
    exact Finset.notMem_empty i hm
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ rank hbad
  have hother : ∑ j ∈ univ.erase i, K i j * w j = ∑ j ∈ univ.erase i, K i j * w' j := by
    apply sum_congr rfl
    intro j hj
    by_cases hz : K i j = 0
    · simp [hz]
    by_cases hh : w j = w' j
    · rw [hh]
    exact False.elim ((not_lt_of_ge (hmax j (by simp [hh])))
      (htri i j (mem_erase.mp hj).1.symm hz))
  have ha := sum_erase_add (s := univ) (fun j => K i j * w j) (mem_univ i)
  have hb := sum_erase_add (s := univ) (fun j => K i j * w' j) (mem_univ i)
  have heq := he i
  have hii : K i i * w i = K i i * w' i := by omega
  exact (mem_filter.mp hi).2 (Nat.eq_of_mul_eq_mul_left (hdiag i) hii)
