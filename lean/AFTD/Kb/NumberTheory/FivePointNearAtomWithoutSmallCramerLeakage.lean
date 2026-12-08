import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight

/-!
# five_point_near_atom_without_small_cramer_leakage

Topic: elementary_number_theory   Node: 7c6cd2151ba3

Provenance: original. Related work: arXiv:2610.16562, Theorem 1 and Conjecture 1

There are five distinct integer vectors P(i) of the radius-five square and positive integer multiplicities X(i) summing to 93 with both weighted coordinate sums zero. Every nonnegative integer zero relation bounded by X is zero or X. Some ordered pair i,j has positive determinant D=det(P(i),P(j)) equal to the sum over outside k of X(k) times gcd(|det(P(j),P(k))|,|det(P(k),P(i))|,D). For every ordered pair with D positive, at least one of the two sums over outside k, respectively of X(k) max(0,det(P(k),P(j))) and X(k) max(0,det(P(i),P(k))), is at least D.
-/

theorem five_point_near_atom_without_small_cramer_leakage :
    ∃ (P : Fin 5 → ℤ×ℤ) (X : Fin 5 → ℤ), Function.Injective P ∧
      (∀ i,P i ∈ int_box_two 5) ∧ (∀ i,0 < X i) ∧ (∑ i,X i)=93 ∧
      (∑ i,X i*(P i).1)=0 ∧ (∑ i,X i*(P i).2)=0 ∧
      (∀ y : Fin 5 → ℤ,(∀ i,0 ≤ y i) → (∀ i,y i ≤ X i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=X) ∧
      (∃ i j, 0 < davenport_det (P i) (P j) ∧
        (∑ k ∈ (Finset.univ.erase i).erase j,X k*(davenport_triangle_weight (P i) (P j) (P k):ℤ))=davenport_det (P i) (P j)) ∧
      ∀ i j,0 < davenport_det (P i) (P j) →
        davenport_det (P i) (P j) ≤ ∑ k ∈ (Finset.univ.erase i).erase j,X k*max 0 (davenport_det (P k) (P j)) ∨
        davenport_det (P i) (P j) ≤ ∑ k ∈ (Finset.univ.erase i).erase j,X k*max 0 (davenport_det (P i) (P k)) := by
  let P : Fin 5 → ℤ×ℤ := ![(-5,5),(-4,-5),(-4,3),(1,-2),(5,3)]
  let X : Fin 5 → ℤ := ![11,37,2,1,42]
  refine ⟨P,X,?_,by decide,by decide,by decide,by decide,by decide,?_,⟨0,1,by decide⟩,by decide⟩
  · intro i j H;fin_cases i <;> fin_cases j <;> norm_num [P] at *
  · intro y lo hi e1 e2
    have l0 := lo 0; have l1 := lo 1; have l2 := lo 2; have l3 := lo 3
    have h0 : y 0 ≤ 11 := hi 0
    have h1 : y 1 ≤ 37 := hi 1
    have h2 : y 2 ≤ 2 := hi 2
    have h3 : y 3 ≤ 1 := hi 3
    rw [Fin.sum_univ_five] at e1 e2
    change y 0*(-5)+y 1*(-4)+y 2*(-4)+y 3*1+y 4*5=0 at e1
    change y 0*5+y 1*(-5)+y 2*3+y 3*(-2)+y 4*3=0 at e2
    have E : y 0+y 2=13*(y 1+y 3-3*y 0-2*y 2) := by linear_combination -3*e1+5*e2
    by_cases zero : y 0+y 2=0
    · left
      have e0 : y 0=0 := by omega
      have e1 : y 1=0 := by omega
      have e2 : y 2=0 := by omega
      have e3 : y 3=0 := by omega
      have e4 : y 4=0 := by omega
      funext i;fin_cases i <;> first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4
    · have k : y 1+y 3-3*y 0-2*y 2=1 := by omega
      right
      have e0 : y 0=11 := by omega
      have e1 : y 1=37 := by omega
      have e2 : y 2=2 := by omega
      have e3 : y 3=1 := by omega
      have e4 : y 4=42 := by omega
      funext i;fin_cases i <;> first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4
