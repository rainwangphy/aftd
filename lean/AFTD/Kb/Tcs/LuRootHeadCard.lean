import AFTD.Prelude
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_root_head_card

Topic: graphs   Node: dd0477797147

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

For a finite field, suppose r≤m and the reduced roots modulo D hit every prescribed r coefficients just below degree m. Then the number of roots is at least q^r. Apply LUHeads.realize to any v : Fin r → F. The image of solutions under LUCover.headVec m r is all of Fin r → F by degree_lt_iff_coeff_zero. Use Finset.card_image_le.
-/

open Polynomial LUCount LUPoly in
theorem lu_root_head_card {F : Type} [Field F] [Fintype F] {K : F} {n m r : ℕ}
    (hr : r ≤ m) {D : F[X]}
    (hit : ∀ L ∈ small F m, ∃ Y ∈ solutions n K D, (Y-L).degree < ↑(m-r)) :
    Nat.card F^r ≤ (solutions n K D).card := by
  classical
  have h_surj : ∀ v : Fin r → F, v ∈ Finset.image (LUCover.headVec m r) (solutions n K D) := by
    intro v
    obtain ⟨L, hLdeg, hLv⟩ := LUHeads.realize hr v
    have hLsmall : L ∈ small F m := mem_small.mpr hLdeg
    obtain ⟨Y, hYsol, hYdiff⟩ := hit L hLsmall
    rw [Finset.mem_image]
    refine ⟨Y, hYsol, ?_⟩
    rw [← hLv]
    ext i
    dsimp [LUCover.headVec]
    have h_coeff : (Y - L).coeff (m - r + (i : ℕ)) = 0 := by
      apply (degree_lt_iff_coeff_zero (Y - L) (m - r)).mp hYdiff
      omega
    rw [coeff_sub] at h_coeff
    exact sub_eq_zero.mp h_coeff
  have h_univ : (Finset.univ : Finset (Fin r → F)) ⊆ Finset.image (LUCover.headVec m r) (solutions n K D) := by
    intro v _
    exact h_surj v
  have h1 := Finset.card_le_card h_univ
  have h2 := Finset.card_image_le (s := solutions n K D) (f := LUCover.headVec m r)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
  rw [Nat.card_eq_fintype_card]
  omega
