import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarFiveLargeObjectiveDetectsPrimitiveCircuit
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.PlanarIntegerCountsOfMinimalMultiset
import AFTD.Kb.NumberTheory.DavenportBoxRankOneMinimalZeroSumBound
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.PlanarCircuitObjective
import AFTD.Kb.Tcs.Wt

/-!
# davenport_box_five_support_above_threshold_contains_corner

Topic: elementary_number_theory   Node: 97745ff66316

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

Every minimal zero sum with five distinct vectors in the radius-m integer square and length strictly greater than 4m²−2m contains a square corner.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem five_large_square_atom_contains_primitive_triangle
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i ∈ int_box_two m) (c : Fin 5 → ℕ) (cp : ∀ i,0 < c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ)))
    (r s : Fin 5) (rank : davenport_det (P r) (P s) ≠ 0)
    (L : ℤ) (len : ∑ i,(c i:ℤ) = L) (long : 3*(4*(m:ℤ)^2) < 4*L) :
    ∃ a b i : Fin 5,0 < davenport_det (P a) (P b) ∧ i ≠ a ∧ i ≠ b ∧
      davenport_triangle_weight (P a) (P b) (P i) = 1 ∧
      L ≤ ((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1) := by
  let w : Fin 5 → ℤ := fun _ => 1
  have form (a b i) : planar_circuit_objective P w a b i = 
      ((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1) := by
    dsimp [w,planar_circuit_objective,davenport_det];ring
  have point (i) : -(m:ℤ) ≤ (P i).1 ∧ (P i).1 ≤ m ∧ -(m:ℤ) ≤ (P i).2 ∧ (P i).2 ≤ m := by
    have h := box i
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have parallel (a b : Fin 5) (ab : a ≠ b) (z : davenport_det (P a) (P b) = 0) :
      ∃ u v : ℤ,u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧ 0 < u*w a+v*w b ∧ u*w a+v*w b < L := by
    have h : 2*(m:ℤ) < L := by nlinarith only [long,sq_nonneg ((m:ℤ)-1),show (2:ℤ) ≤ m by exact_mod_cast hm]
    have decideSign (u v : ℤ) (xx : u*(P a).1+v*(P b).1 = 0) (yy : u*(P a).2+v*(P b).2 = 0)
        (ne : u+v ≠ 0) (lo : -(2*(m:ℤ)) ≤ u+v) (hi : u+v ≤ 2*(m:ℤ)) :
        ∃ u v : ℤ,u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧ 0 < u*w a+v*w b ∧ u*w a+v*w b < L := by
      rcases lt_or_gt_of_ne ne with n|p
      · exact ⟨-u,-v,by linear_combination -xx,by linear_combination -yy,by simp [w];omega,by simp [w];omega⟩
      · exact ⟨u,v,xx,yy,by simpa [w] using p,by simp [w];omega⟩
    obtain ⟨ax,bx,ay,by'⟩ := point a
    obtain ⟨cx,dx,cy,dy⟩ := point b
    dsimp [davenport_det] at z
    by_cases eq : (P a).1 = (P b).1
    · have neq : (P a).2 ≠ (P b).2 := fun he => ab (inj (Prod.ext eq he))
      exact decideSign (P b).2 (-(P a).2) (by linear_combination z) (by ring) (by omega) (by omega) (by omega)
    · exact decideSign (P b).1 (-(P a).1) (by ring) (by linear_combination -z) (by omega) (by omega) (by omega)
  obtain ⟨a,b,i,det,ia,ib,wt,big⟩ := planar_five_large_objective_detects_primitive_circuit P c cp zero minimal r s rank w L
    (4*(m:ℤ)^2) (by nlinarith only [sq_nonneg ((m:ℤ)-1),show (2:ℤ) ≤ m by exact_mod_cast hm]) long (by simpa [w] using len)
    (fun a b i => by rw [form];exact (le_abs_self _).trans (integer_square_triangle_determinant_bound m
      (by positivity) (P a) (P b) (P i) (point a) (point b) (point i))) parallel
  exact ⟨a,b,i,det,ia,ib,wt,(form a b i) ▸ big⟩

theorem davenport_box_five_support_above_threshold_contains_corner
    (m : ℕ) (hm : 2 ≤ m) (s : Multiset (ℤ×ℤ)) (minimal : multiset_is_minimal_zero_sum s)
    (box : ∀ v ∈ s,v ∈ int_box_two m) (support : s.toFinset.card = 5) (long : 4*m^2-2*m < s.card) :
    ∃ v ∈ s, |v.1| = (m:ℤ) ∧ |v.2| = (m:ℤ) := by
  classical
  by_cases line : ∀ u ∈ s,∀ v ∈ s,u.1*v.2-u.2*v.1 = 0
  · have sz := davenport_box_rank_one_minimal_zero_sum_bound m (by omega) s minimal box line
    have : 4*m ≤ 4*m^2 := by nlinarith
    omega
  push_neg at line
  obtain ⟨u,hu,v,hv,det⟩ := line
  let e : Fin 5 ≃ s.toFinset := (Finset.equivFinOfCardEq support).symm
  let P : Fin 5 → ℤ×ℤ := fun i => (e i).val
  let c : Fin 5 → ℕ := fun i => s.count (P i)
  have mem (i) : P i ∈ s := Multiset.mem_toFinset.mp (e i).property
  have bx (i) := box _ (mem i)
  have orig : s = ∑ i,Multiset.replicate (c i) (P i) := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq s]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,c,P] using
      (e.sum_comp (fun p : s.toFinset => s.count p.val • ({p.val} : Multiset (ℤ×ℤ)))).symm
  obtain ⟨xx,yy,minimal'⟩ := planar_integer_counts_of_minimal_multiset P c s minimal orig
  let r := e.symm ⟨u,Multiset.mem_toFinset.mpr hu⟩
  let t := e.symm ⟨v,Multiset.mem_toFinset.mpr hv⟩
  have duv : davenport_det (P r) (P t) ≠ 0 := by simpa [P,r,t,davenport_det] using det
  have sz : (∑ i,(c i:ℤ)) = (s.card:ℤ) := by rw [← Nat.cast_sum,orig];simp [Multiset.card_sum]
  have nonneg : 2*m ≤ 4*m^2 := by nlinarith
  have cast : (4*(m:ℤ)^2-2*m) < s.card := by
    have h : ((4*m^2-2*m:ℕ):ℤ) < (s.card:ℤ) := by exact_mod_cast long
    rw [Nat.cast_sub nonneg] at h;push_cast at h;exact h
  obtain ⟨a,b,i,_,_,_,_,h⟩ := five_large_square_atom_contains_primitive_triangle m (by omega) P
    (Subtype.val_injective.comp e.injective) bx c (fun i => Multiset.count_pos.mpr (mem i)) ⟨xx,yy⟩
    (fun y hy bounds => minimal' y (fun i => (bounds i).1) (fun i => (bounds i).2) hy.1 hy.2)
    r t duv s.card sz (by nlinarith only [cast,mul_nonneg (show (0:ℤ) ≤ m by positivity) (show 0 ≤ (m:ℤ)-2 by omega)])
  have hh := cast.trans_le h
  have z := le_abs_self (((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1))
  have hh' : ((4*m^2-2*m:ℕ):ℤ) < (((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1)).natAbs := by
    rw [Nat.cast_sub nonneg,Int.natCast_natAbs];push_cast;exact hh.trans_le z
  obtain ⟨_,A|B|C⟩ := integer_box_near_max_triangle_boundary_corner m (by omega) (P a) (P b) (P i) (bx a) (bx b) (bx i)
    (by exact_mod_cast hh')
  · exact ⟨_,mem a,A⟩
  · exact ⟨_,mem b,B⟩
  · exact ⟨_,mem i,C⟩
