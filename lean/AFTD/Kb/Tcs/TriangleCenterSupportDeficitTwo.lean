import AFTD.Prelude
import AFTD.Kb.Tcs.TriangleSupportMomentResidualColumns
import AFTD.Kb.Tcs.TriangleSupportMomentRowIdentities1
import AFTD.Kb.Tcs.TriangleSupportMomentRowIdentities2
import AFTD.Kb.Tcs.TriangleSupportMomentRowIdentities3
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.NormalizedTriangleSupportProfile
import AFTD.Kb.Tcs.TrianglePartialCenterWeight
import AFTD.Kb.Tcs.Monomial

/-!
# triangle_center_support_deficit_two

Topic: combinatorics   Node: e6b91bfe0c84

Provenance: original. Related work: Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

For every real mass assignment x to the subsets of four labeled rows, if x is a normalized triangle support profile (normalized_triangle_support_profile), its triangle_partial_center_weight is strictly greater than (1−exp(−1))².
-/

namespace TriangleMomentCertificate
open TransversalMoments
theorem check0 : clean (discardZero zeros (block rows moves0)) = (List.ofFn r0).flatten := triangle_support_moment_row_identities_1.1
theorem check1 : clean (discardZero zeros (block rows moves1)) = (List.ofFn r1).flatten := triangle_support_moment_row_identities_1.2.1
theorem check2 : clean (discardZero zeros (block rows moves2)) = (List.ofFn r2).flatten := triangle_support_moment_row_identities_1.2.2.1
theorem check3 : clean (discardZero zeros (block rows moves3)) = (List.ofFn r3).flatten := triangle_support_moment_row_identities_1.2.2.2.1
theorem check4 : clean (discardZero zeros (block rows moves4)) = (List.ofFn r4).flatten := triangle_support_moment_row_identities_1.2.2.2.2.1
theorem check5 : clean (discardZero zeros (block rows moves5)) = (List.ofFn r5).flatten := triangle_support_moment_row_identities_1.2.2.2.2.2.1
theorem check6 : clean (discardZero zeros (block rows moves6)) = (List.ofFn r6).flatten := triangle_support_moment_row_identities_1.2.2.2.2.2.2.1
theorem check7 : clean (discardZero zeros (block rows moves7)) = (List.ofFn r7).flatten := triangle_support_moment_row_identities_1.2.2.2.2.2.2.2.1
theorem check8 : clean (discardZero zeros (block rows moves8)) = (List.ofFn r8).flatten := triangle_support_moment_row_identities_1.2.2.2.2.2.2.2.2.1
theorem check9 : clean (discardZero zeros (block rows moves9)) = (List.ofFn r9).flatten := triangle_support_moment_row_identities_1.2.2.2.2.2.2.2.2.2
end TriangleMomentCertificate

namespace TriangleMomentCertificate
open TransversalMoments
theorem check10 : clean (discardZero zeros (block rows moves10)) = (List.ofFn r10).flatten := triangle_support_moment_row_identities_2.1
theorem check11 : clean (discardZero zeros (block rows moves11)) = (List.ofFn r11).flatten := triangle_support_moment_row_identities_2.2.1
theorem check12 : clean (discardZero zeros (block rows moves12)) = (List.ofFn r12).flatten := triangle_support_moment_row_identities_2.2.2.1
theorem check13 : clean (discardZero zeros (block rows moves13)) = (List.ofFn r13).flatten := triangle_support_moment_row_identities_2.2.2.2.1
theorem check14 : clean (discardZero zeros (block rows moves14)) = (List.ofFn r14).flatten := triangle_support_moment_row_identities_2.2.2.2.2.1
theorem check15 : clean (discardZero zeros (block rows moves15)) = (List.ofFn r15).flatten := triangle_support_moment_row_identities_2.2.2.2.2.2.1
theorem check16 : clean (discardZero zeros (block rows moves16)) = (List.ofFn r16).flatten := triangle_support_moment_row_identities_2.2.2.2.2.2.2.1
theorem check17 : clean (discardZero zeros (block rows moves17)) = (List.ofFn r17).flatten := triangle_support_moment_row_identities_2.2.2.2.2.2.2.2.1
theorem check18 : clean (discardZero zeros (block rows moves18)) = (List.ofFn r18).flatten := triangle_support_moment_row_identities_2.2.2.2.2.2.2.2.2.1
theorem check19 : clean (discardZero zeros (block rows moves19)) = (List.ofFn r19).flatten := triangle_support_moment_row_identities_2.2.2.2.2.2.2.2.2.2
end TriangleMomentCertificate

namespace TriangleMomentCertificate
open TransversalMoments
theorem check20 : clean (discardZero zeros (block rows moves20)) = (List.ofFn r20).flatten := triangle_support_moment_row_identities_3.1
theorem check21 : clean (discardZero zeros (block rows moves21)) = (List.ofFn r21).flatten := triangle_support_moment_row_identities_3.2.1
theorem check22 : clean (discardZero zeros (block rows moves22)) = (List.ofFn r22).flatten := triangle_support_moment_row_identities_3.2.2.1
theorem check23 : clean (discardZero zeros (block rows moves23)) = (List.ofFn r23).flatten := triangle_support_moment_row_identities_3.2.2.2.1
theorem check24 : clean (discardZero zeros (block rows moves24)) = (List.ofFn r24).flatten := triangle_support_moment_row_identities_3.2.2.2.2
end TriangleMomentCertificate

namespace TriangleMomentCertificate
open TransversalMoments
theorem column0 : fixed 0 ≤ negativeMass (clean (column grid 0)) := triangle_support_moment_residual_columns.1
theorem column1 : fixed 1 ≤ negativeMass (clean (column grid 1)) := triangle_support_moment_residual_columns.2.1
theorem column2 : fixed 2 ≤ negativeMass (clean (column grid 2)) := triangle_support_moment_residual_columns.2.2.1
theorem column3 : fixed 3 ≤ negativeMass (clean (column grid 3)) := triangle_support_moment_residual_columns.2.2.2.1
theorem column4 : fixed 4 ≤ negativeMass (clean (column grid 4)) := triangle_support_moment_residual_columns.2.2.2.2.1
theorem column5 : fixed 5 ≤ negativeMass (clean (column grid 5)) := triangle_support_moment_residual_columns.2.2.2.2.2.1
theorem column6 : fixed 6 ≤ negativeMass (clean (column grid 6)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.1
theorem column7 : fixed 7 ≤ negativeMass (clean (column grid 7)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.1
theorem column8 : fixed 8 ≤ negativeMass (clean (column grid 8)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.1
theorem column9 : fixed 9 ≤ negativeMass (clean (column grid 9)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.1
theorem column10 : fixed 10 ≤ negativeMass (clean (column grid 10)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.2.1
theorem column11 : fixed 11 ≤ negativeMass (clean (column grid 11)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.2.2.1
theorem column12 : fixed 12 ≤ negativeMass (clean (column grid 12)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem column13 : fixed 13 ≤ negativeMass (clean (column grid 13)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem column14 : fixed 14 ≤ negativeMass (clean (column grid 14)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem column15 : fixed 15 ≤ negativeMass (clean (column grid 15)) := triangle_support_moment_residual_columns.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end TriangleMomentCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace TriangleMomentCertificate
open TransversalMoments
theorem polynomial_bound (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1)
    (hr : correctRows x rows) (hz : ∀ z ∈ zeros, monomial x z=0) :
    (3996:ℝ)/10000 ≤ (1-(5/8:ℝ)*monomial x 17)*coverSum (monomial x) coversV + (5/8:ℝ)*monomial x 17*coverSum (monomial x) coversW := by
  have hc : ∀ r ∈ cor, value (monomial x) (List.ofFn r).flatten ≤ 0 := by
    intro r hrm
    simp only [cor,List.mem_cons,List.not_mem_nil,or_false] at hrm
    rcases hrm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row_accepted x hx rows hr zeros hz moves0 r0 check0
    · exact row_accepted x hx rows hr zeros hz moves1 r1 check1
    · exact row_accepted x hx rows hr zeros hz moves2 r2 check2
    · exact row_accepted x hx rows hr zeros hz moves3 r3 check3
    · exact row_accepted x hx rows hr zeros hz moves4 r4 check4
    · exact row_accepted x hx rows hr zeros hz moves5 r5 check5
    · exact row_accepted x hx rows hr zeros hz moves6 r6 check6
    · exact row_accepted x hx rows hr zeros hz moves7 r7 check7
    · exact row_accepted x hx rows hr zeros hz moves8 r8 check8
    · exact row_accepted x hx rows hr zeros hz moves9 r9 check9
    · exact row_accepted x hx rows hr zeros hz moves10 r10 check10
    · exact row_accepted x hx rows hr zeros hz moves11 r11 check11
    · exact row_accepted x hx rows hr zeros hz moves12 r12 check12
    · exact row_accepted x hx rows hr zeros hz moves13 r13 check13
    · exact row_accepted x hx rows hr zeros hz moves14 r14 check14
    · exact row_accepted x hx rows hr zeros hz moves15 r15 check15
    · exact row_accepted x hx rows hr zeros hz moves16 r16 check16
    · exact row_accepted x hx rows hr zeros hz moves17 r17 check17
    · exact row_accepted x hx rows hr zeros hz moves18 r18 check18
    · exact row_accepted x hx rows hr zeros hz moves19 r19 check19
    · exact row_accepted x hx rows hr zeros hz moves20 r20 check20
    · exact row_accepted x hx rows hr zeros hz moves21 r21 check21
    · exact row_accepted x hx rows hr zeros hz moves22 r22 check22
    · exact row_accepted x hx rows hr zeros hz moves23 r23 check23
    · exact row_accepted x hx rows hr zeros hz moves24 r24 check24
  have hcol (j : Fin 16) : fixed j ≤ negativeMass (clean (column grid j)) := by
    fin_cases j
    · exact column0
    · exact column1
    · exact column2
    · exact column3
    · exact column4
    · exact column5
    · exact column6
    · exact column7
    · exact column8
    · exact column9
    · exact column10
    · exact column11
    · exact column12
    · exact column13
    · exact column14
    · exact column15
  have h := table_bound x hx biasRow cor fixed hc hcol
  rw [fixed_sum,←bias_check,value_clean,value_discardZero x zeros hz] at h
  simp only [bias,value_cons,obj,value_append,value_shift,value_coverForm,monomial_one] at h
  norm_num at h
  linarith only [h]

end TriangleMomentCertificate

namespace TriangleMomentCertificate
open Finset TransversalMoments
def codes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41]
def desc := columnSupport 4 rows

theorem first_three_lower (y : ℕ → ℝ) (hy : ∀ p, 0≤ y p ∧ y p≤ 1) (hr : correctRows y rows) :
    (5:ℝ)/12 ≤ coverSum (monomial y) coversW := by
  let f := monomial y
  have h0 := hr [2,5,11,19,29,37] (by decide)
  have h1 := hr [3,5,13,23,29,41] (by decide)
  have h2 := hr [7,11,13,31,37,41] (by decide)
  change f 2 + (f 5 + (f 11 + (f 19 + (f 29 + (f 37 + 0)))))=1 at h0
  change f 3 + (f 5 + (f 13 + (f 23 + (f 29 + (f 41 + 0)))))=1 at h1
  change f 7 + (f 11 + (f 13 + (f 31 + (f 37 + (f 41 + 0)))))=1 at h2
  have hpos (i j : ℕ) : 0≤ f i+f j := add_nonneg (monomial_range y hy i).1 (monomial_range y hy j).1
  have h := triangle_base_polynomial (f 2+f 19) (f 3+f 23) (f 7+f 31) (f 5+f 29) (f 11+f 37) (f 13+f 41)
    (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) (by linarith) (by linarith) (by linarith)
  change (5:ℝ)/12 ≤ coverSum f coversW
  unfold coverSum coversW
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.prod_cons,List.prod_nil,mul_one,add_zero]
  linarith only [h]
end TriangleMomentCertificate
namespace TriangleMomentCertificate
open Finset TransversalMoments
theorem certified_triangle_objective (x : Finset (Fin 4) → ℝ)
    (hx : ∀ S, 0≤ x S ∧ x S≤ 1)
    (hrows : ∀ i : Fin 4, ∑ S ∈ classes.filter (fun S => i∈S), x S=1) :
    let z := x {3}
    let w := psi triangle (fun S => if S∈actual then x S else 0)
    let v := psi univ (fun S => if S∈actual then x S else 0)
    (1-Real.exp (-1))^2 < w+(v-w)*Real.exp (-z) := by
  let y := primeMass codes desc x
  have hy := primeMass_range codes desc x hx
  have hr : correctRows y rows := table_rows_correct rows codes desc classes x (by decide) (by decide) hrows
  have hv := supported_table_lower (univ : Finset (Fin 4)) x (fun S => (hx S).1) codes desc coversV actual
    (by decide) (by decide) (by decide)
  have hw := supported_table_lower triangle x (fun S => (hx S).1) codes desc coversW actual
    (by decide) (by decide) (by decide)
  have hc := polynomial_bound y hy hr (by simp [zeros])
  have hz : monomial y 17 = x {3} := by
    rw [monomial_prime _ (by decide)]
    change (if 17 ∈ codes then x (desc 17) else 0) = _
    rw [if_pos (by decide),show desc 17 = ({3} : Finset (Fin 4)) by decide]
  rw [hz] at hc
  exact triangle_transfer_all (hx {3}).1 (hx {3}).2 hw hv (first_three_lower y hy hr) hc
end TriangleMomentCertificate

open Finset TransversalMoments TriangleMomentCertificate

theorem triangle_center_support_deficit_two (x : Finset (Fin 4) → ℝ) (hdom : normalized_triangle_support_profile x) :
    (1 - Real.exp (-1)) ^ 2 < triangle_partial_center_weight x := by exact TriangleMomentCertificate.certified_triangle_objective x hdom.1 hdom.2
