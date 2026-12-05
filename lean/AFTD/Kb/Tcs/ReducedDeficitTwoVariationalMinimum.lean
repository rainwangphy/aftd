import AFTD.Prelude
import AFTD.Kb.Tcs.FiveListAdmissibleSupportDeficitTwo
import AFTD.Kb.Tcs.TriangleCenterSupportDeficitTwo
import AFTD.Kb.Tcs.FiveRowSupportWeight
import AFTD.Kb.Tcs.NormalizedTriangleSupportProfile
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.AdmissibleFiveRowSupportProfile
import AFTD.Kb.Tcs.TrianglePartialCenterWeight

/-!
# reduced_deficit_two_variational_minimum

Topic: combinatorics   Node: 1b2b4bcf4c94

Provenance: original. Related work: Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

Let the reduced triangle infimum range over normalized triangle support masses, treating the center-only singleton as missing mass, and let the five-list infimum range over admissible normalized masses on supports of size at most three. The minimum of (1−exp(−1))² and these two real infima equals (1−exp(−1))².
-/

namespace TransversalVariational
open Finset TransversalMoments
open scoped Classical

def singletons (n : ℕ) (S : Finset (Fin n)) : ℝ := if S.card=1 then 1 else 0

theorem singleton_rows {n : ℕ} (C : Finset (Finset (Fin n)))
    (hc : ∀ i : Fin n, ((C.filter (fun S => i∈S)).filter (fun S => S.card=1)).card=1) (i : Fin n) :
    ∑ S ∈ C.filter (fun S => i∈S), singletons n S=1 := by
  simp only [singletons,Finset.sum_boole,hc,Nat.cast_one]
theorem singleton_bounds (n : ℕ) (S : Finset (Fin n)) : 0≤ singletons n S ∧ singletons n S≤ 1 := by
  unfold singletons
  split <;> norm_num

theorem triangle_nonempty : (triangle_partial_center_weight '' {x | normalized_triangle_support_profile x}).Nonempty := by
  refine ⟨_,singletons 4,⟨singleton_bounds _,singleton_rows _ (by decide)⟩,rfl⟩
theorem five_nonempty : (five_row_support_weight '' {x | admissible_five_row_support_profile x}).Nonempty := by
  refine ⟨_,singletons 5,⟨singleton_bounds _,singleton_rows _ (by decide),?_⟩,rfl⟩
  intro S hS T hT h
  have hn := (show ∀ S T : Finset (Fin 5), S∪T=univ → ¬(S.card=1 ∧ T.card=1) by decide) S T h
  by_cases hs : S.card=1 <;> by_cases ht : T.card=1 <;> simp_all [singletons]
end TransversalVariational
open Finset TransversalMoments TransversalVariational

theorem reduced_deficit_two_variational_minimum :
    min ((1-Real.exp (-1))^2)
      (min (sInf (triangle_partial_center_weight '' {x | normalized_triangle_support_profile x})) (sInf (five_row_support_weight '' {x | admissible_five_row_support_profile x})))
      = (1-Real.exp (-1))^2 := by
  apply min_eq_left
  apply le_min
  · apply le_csInf triangle_nonempty
    rintro y ⟨x,⟨hx,hr⟩,rfl⟩
    exact (triangle_center_support_deficit_two x ⟨hx,hr⟩).le
  · apply le_csInf five_nonempty
    rintro y ⟨x,⟨hx,hr,had⟩,rfl⟩
    exact (deficit_two_base_lt.le.trans (by norm_num : (3996:ℝ)/10000≤ 2/5)).trans
      (five_list_admissible_support_deficit_two x ⟨hx,hr,had⟩)
