import AFTD.Prelude

/-!
# f2_sum_monomial_ne_univ

Topic: combinatorics   Node: dacd7bb37cf2

Provenance: helper lemma. arXiv:2612.27199, proof of Lemma 3.2

For any proper subset I of Fin n (I != Finset.univ), the sum over all x in F_2^n of prod_{i in I} x i equals 0 in F_2.
-/

/-- The sum of a multilinear monomial over F_2^n vanishes if the index set is not the whole set. -/
theorem f2_sum_monomial_ne_univ {n : ℕ} (I : Finset (Fin n)) (hI : I ≠ Finset.univ) : (∑ x : Fin n → ZMod 2, ∏ i ∈ I, x i) = (0 : ZMod 2) := by
  open Finset in
  let g : Fin n → ZMod 2 → ZMod 2 := fun i y => if i ∈ I then y else 1
  have h_prod : ∀ x : Fin n → ZMod 2, (∏ i ∈ I, x i) = ∏ i : Fin n, g i (x i) := by
    intro x
    simp only [g]
    simp
  have h_sum : (∑ x : Fin n → ZMod 2, ∏ i ∈ I, x i) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset (ZMod 2))), ∏ i : Fin n, g i (x i) := by
    rw [Fintype.piFinset_univ]
    simp_rw [h_prod]
  rw [h_sum, sum_prod_piFinset]
  have ⟨i0, hi0⟩ : ∃ i0, i0 ∉ I := by
    by_contra! h
    apply hI
    ext x
    simp [h x]
  apply prod_eq_zero (mem_univ i0)
  have hg : (fun y : ZMod 2 => g i0 y) = fun _ => 1 := by
    ext y
    simp only [g, if_neg hi0]
  rw [hg]
  decide
