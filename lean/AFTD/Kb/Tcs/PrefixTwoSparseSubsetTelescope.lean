import AFTD.Prelude

/-!
# prefix_two_sparse_subset_telescope

Topic: combinatorics   Node: 86d843598d29

Provenance: helper lemma. OP-4561, IN-3025, Section 6 of https://hexagonmath.org/pdf/2612.08645v1. Common summation step for the limitations of centered subset bounds for stars in prefix_beck_fiala_sparsity_two.

Let V be a finite set, F a real function on finite subsets and a a real weight per element. Suppose that for every i in V and every partition S,T of V without i, adding i to both sets increases the sum of their function values by at least twice a(i). Then the sum of weights on V is at most F(V) minus F of the empty set.
-/

open Finset

theorem prefix_two_sparse_subset_telescope {α : Type} [DecidableEq α] (V : Finset α)
    (F : Finset α → ℝ) (a : α → ℝ)
    (h : ∀ i ∈ V, ∀ S T : Finset α, Disjoint S T → S ∪ T = V.erase i →
      2 * a i ≤ F (insert i S) + F (insert i T) - F S - F T) :
    ∑ i ∈ V, a i ≤ F V - F ∅ := by
  have go (M S T : Finset α) (hMS : Disjoint M S) (hMT : Disjoint M T)
      (hST : Disjoint S T) (hV : S ∪ M ∪ T = V) :
      2 * ∑ i ∈ M, a i ≤ F (S ∪ M) + F (T ∪ M) - F S - F T := by
    induction M using Finset.induction_on generalizing S T with
    | empty => simp
    | @insert i M hi ih =>
      obtain ⟨hiS,hMS⟩ := disjoint_insert_left.mp hMS
      obtain ⟨hiT,hMT⟩ := disjoint_insert_left.mp hMT
      have hiv : i ∈ V := by rw [← hV]; simp
      have hp := h i hiv S (T ∪ M) (disjoint_union_right.mpr ⟨hST,hMS.symm⟩) (by
        rw [← hV]
        ext x
        simp only [mem_erase, mem_union, mem_insert]
        grind)
      have hr := ih (insert i S) T (disjoint_insert_right.mpr ⟨hi,hMS⟩) hMT
        (disjoint_insert_left.mpr ⟨hiT,hST⟩) (by simpa only [union_insert, insert_union] using hV)
      rw [sum_insert hi]
      simp only [union_insert, insert_union] at hr ⊢
      linarith only [hp, hr]
  have H := go V ∅ ∅ (by simp) (by simp) (by simp) (by simp)
  simp only [empty_union] at H
  linarith only [H]
