import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.SupportColorCoverIffFamilyTransversal
import AFTD.Kb.Tcs.SupportMinimalCoverWeightSum
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence

/-!
# uniform_transversal_weight_support_formula

Topic: combinatorics   Node: 67e9725bb624

Provenance: helper lemma. Support-polynomial representation, arXiv:2612.00371 section 7.1; used for the finite two-deletion obstruction.

For a family whose colors are partitioned into support classes of given sizes, the minimal-transversal weight equals the sum over minimal covers of the active list indices of the products of normalized class sizes.
-/

open Finset Classical
set_option maxHeartbeats 3000000

theorem uniform_transversal_weight_support_formula (m k N : ℕ) (support : Fin k → Finset (Fin m)) (counts : Fin k → ℕ)
    (hcounts : ∀ i, counts i ≤ N) (J : Finset (Fin m)) (s : ℕ) :
    uniform_minimal_transversal_weight s (J.image (fun j => (Finset.univ : Finset (Fin k × Fin N)).filter
        (fun c => c.2.val < counts c.1 ∧ j ∈ support c.1))) =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun T => (∀ j ∈ J, ∃ i ∈ T, j ∈ support i) ∧
          ∀ U ⊂ T, ¬ (∀ j ∈ J, ∃ i ∈ U, j ∈ support i)),
        ∏ i ∈ T, (counts i : ℝ) / s := by
  classical
  let valid (i : Fin k) : Finset (Fin N) := Finset.univ.filter (fun c => c.val < counts i)
  have hcard (i : Fin k) : (valid i).card = counts i := by
    have h : (Finset.univ : Finset (Fin (counts i))).card = (valid i).card := by
      apply Finset.card_bij (fun a _ => (⟨a.val, lt_of_lt_of_le a.isLt (hcounts i)⟩ : Fin N))
      · intro a ha
        simp [valid, a.isLt]
      · intro a ha b hb hab
        exact Fin.ext (congrArg (fun z : Fin N => z.val) hab)
      · intro b hb
        have hb' : b.val < counts i := by simpa [valid] using hb
        exact ⟨⟨b.val,hb'⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using h.symm
  let A := J.image (fun j => (Finset.univ : Finset (Fin k × Fin N)).filter
    (fun c => c.2.val < counts c.1 ∧ j ∈ support c.1))
  have hfamily : J.image (fun j => (Finset.univ : Finset (Fin k × Fin N)).filter
      (fun c => c.2 ∈ valid c.1 ∧ j ∈ support c.1)) = A := by
    dsimp only [A]
    congr 1
    funext j
    ext c
    simp [valid]
  have hhit (X : Finset (Fin k × Fin N)) :
      (∀ E ∈ A, (X ∩ E).Nonempty) ↔ ts1521_color_cover J support valid X := by
    have h := (support_color_cover_iff_family_transversal J support valid X).symm
    rw [hfamily] at h
    exact h
  have hfilter : (Finset.univ : Finset (Finset (Fin k × Fin N))).filter
      (fun X => (∀ E ∈ A, (X ∩ E).Nonempty) ∧
        ∀ Y ⊂ X, ¬ (∀ E ∈ A, (Y ∩ E).Nonempty)) =
    (Finset.univ : Finset (Finset (Fin k × Fin N))).filter
      (fun X => ts1521_color_cover J support valid X ∧ ∀ Y ⊂ X, ¬ ts1521_color_cover J support valid Y) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hhit]
  change uniform_minimal_transversal_weight s A = _
  unfold uniform_minimal_transversal_weight
  dsimp only
  simp_rw [hhit]
  rw [support_minimal_cover_weight_sum]
  apply Finset.sum_congr
  · ext T
    simp [ts1521_index_cover]
  · intro T hT
    apply Finset.prod_congr rfl
    intro i hi
    rw [hcard]
    ring
