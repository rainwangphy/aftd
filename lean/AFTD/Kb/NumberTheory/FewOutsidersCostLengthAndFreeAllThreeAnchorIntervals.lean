import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.NearSquareAtomConcentratedOnThreeSitesExpandsIntoOnePrimitiveTriangle
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# few_outsiders_cost_length_and_free_all_three_anchor_intervals

Topic: elementary_number_theory   Node: b3b8ef4d767f

Provenance: helper lemma. OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

Let m ≥ 3 be a natural radius and P₀,P₁,P₂ distinct lattice sites of [−m,m]² listed with nonnegative oriented doubled area. Take positive natural multiplicities Nᵢ on them and a finite indexed family Q of h further terms from the square, each distinct from the three sites but possibly repeating one another. Suppose h ≥ 2, 128(h+1)² ≤ m and the resulting multiset S is minimal zero-sum of length L ≥ 4m²−2m. Then L+h ≤ 4m²−q, where q is the least prime not dividing m. For any subset Z of indices of Q and any signed integer coefficients x on the three sites, if the sum over Z plus the combination of the three sites with coefficients x vanishes, then |Z|+Σᵢ xᵢ is at most zero or at least L.
-/

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2200000

set_option maxRecDepth 15000

namespace AftdTriangleCosts

private def cost_three_block_value (P : Fin 3 → ℤ × ℤ) (u : Fin 3 → ℤ) : ℤ × ℤ :=
  (u 0 * (P 0).1 + u 1 * (P 1).1 + u 2 * (P 2).1,
   u 0 * (P 0).2 + u 1 * (P 1).2 + u 2 * (P 2).2)

private def cost_three_cofactor (P : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ :=
  davenport_det (P (i+1)) (P (i+2))

private theorem cost_cofactor_vanishes (P : Fin 3 → ℤ × ℤ) :
    cost_three_block_value P (cost_three_cofactor P) = 0 := by
  apply Prod.ext <;> dsimp [cost_three_block_value,cost_three_cofactor,davenport_det] <;> ring

private theorem cost_cofactor_multiple (P : Fin 3 → ℤ × ℤ) (u : Fin 3 → ℤ)
    (hD : 0 < cost_three_cofactor P 2)
    (prim : davenport_triangle_weight (P 0) (P 1) (P 2) = 1)
    (eq : cost_three_block_value P u = 0) :
    ∃ n : ℤ, ∀ i, u i=n*cost_three_cofactor P i := by
  let a := P 0
  let b := P 1
  let c := P 2
  let D := davenport_det a b
  change 0 < D at hD
  have e1 : u 0*a.1+u 1*b.1+u 2*c.1=0 := congrArg Prod.fst eq
  have e2 : u 0*a.2+u 1*b.2+u 2*c.2=0 := congrArg Prod.snd eq
  have dv := davenport_triangle_weight_dvd_third_coefficient a b c (0,0) (u 0) (u 1) (u 2) e1.symm e2.symm
  have w0 : davenport_triangle_weight a b (0,0)=D.natAbs := by simp [davenport_triangle_weight,davenport_det,D]
  change davenport_triangle_weight a b c=1 at prim
  rw [w0,prim,mul_one] at dv
  have dc : (D.natAbs:ℤ) ∣ ((u 2).natAbs:ℤ) := by exact_mod_cast dv
  rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hD] at dc
  obtain ⟨n,hn⟩ := (dvd_abs D (u 2)).mp dc
  refine ⟨n,?_⟩
  intro i
  fin_cases i
  · change u 0=n*davenport_det b c
    apply mul_left_cancel₀ hD.ne'
    rw [hn] at e1 e2
    dsimp [D,davenport_det] at *
    linear_combination b.2*e1-b.1*e2
  · change u 1=n*davenport_det c a
    apply mul_left_cancel₀ hD.ne'
    rw [hn] at e1 e2
    dsimp [D,davenport_det] at *
    linear_combination a.1*e2-a.2*e1
  · change u 2=n*D
    rw [hn,mul_comm]

end AftdTriangleCosts

open AftdTriangleCosts

theorem few_outsiders_cost_length_and_free_all_three_anchor_intervals
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3 ≤ m) (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ)
    (Q : ι → ℤ×ℤ) (pb : ∀ i,P i∈int_box_two m) (qb : ∀ j,Q j∈int_box_two m)
    (n : ∀ i,0<N i)
    (inj : Function.Injective P) 
    (many : 2≤Fintype.card ι) (few : 128*(Fintype.card ι+1)^2 ≤ m)
    (S : Multiset (ℤ×ℤ)) (form : S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+(Finset.univ : Finset ι).val.map Q)
    (amin : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (oriented : 0≤davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0))
    (outside : ∀ j i,Q j≠P i) :
    S.card+Fintype.card ι ≤ 4*m^2-nat_least_prime_not_dvd m ∧
    ∀ (Z : Finset ι) (x : Fin 3 → ℤ),
      (∑ i,x i*(P i).1)+(∑ j∈Z,(Q j).1)=0 →
      (∑ i,x i*(P i).2)+(∑ j∈Z,(Q j).2)=0 →
      (∑ i,x i)+Z.card≤0 ∨ (S.card:ℤ)≤(∑ i,x i)+Z.card := by
  classical
  obtain ⟨prim,pos,w,lift,filled⟩:=near_square_atom_concentrated_on_three_sites_expands_into_one_primitive_triangle
    m hm P N Q pb qb n inj many few S form amin near oriented
  let r (j) := ∑ i,w j i
  let C:=cost_three_cofactor P
  let W:=∑ i,C i
  have live (j) : 2≤r j := by
    obtain ⟨nn,pp,x,y⟩:=lift j
    have a:=nn 0;have b:=nn 1;have c:=nn 2
    dsimp [r]
    rw [Fin.sum_univ_three] at pp x y ⊢
    by_contra! small
    rcases (show w j 0=1 ∧ w j 1=0 ∧ w j 2=0 ∨ w j 0=0 ∧ w j 1=1 ∧ w j 2=0 ∨
        w j 0=0 ∧ w j 1=0 ∧ w j 2=1 by omega) with ⟨h,k,l⟩|⟨h,k,l⟩|⟨h,k,l⟩
    · exact outside j 0 (Prod.ext (by simpa [h,k,l] using x) (by simpa [h,k,l] using y))
    · exact outside j 1 (Prod.ext (by simpa [h,k,l] using x) (by simpa [h,k,l] using y))
    · exact outside j 2 (Prod.ext (by simpa [h,k,l] using x) (by simpa [h,k,l] using y))
  have total : W=(S.card:ℤ)+∑ j,(r j-1) := by
    have h : S.card=N 0+N 1+N 2+Fintype.card ι:=by rw [form];simp
    have v : (∑ i,((N i:ℤ)+∑ j,w j i))=W:=Finset.sum_congr rfl (fun i _ => filled i)
    rw [Finset.sum_add_distrib,Finset.sum_comm,Fin.sum_univ_three] at v
    rw [h,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_add]
    dsimp only [r]
    linarith only [v]
  constructor
  · have ld:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) (f:=fun _ => (1:ℤ)) (g:=fun j => r j-1)
      (fun j _ => by have:=live j;omega)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ld
    have cap:=primitive_signed_box_triangle_bound m (by omega) _ _ _ (pb 0) (pb 1) (pb 2) prim
    have eq : ((P 1).1-(P 0).1)*((P 2).2-(P 0).2)-((P 1).2-(P 0).2)*((P 2).1-(P 0).1)=W := by
      dsimp [W]
      rw [Fin.sum_univ_three]
      dsimp [C,cost_three_cofactor,davenport_det];ring
    rw [eq] at cap
    omega
  intro Z x sx sy
  let t (i) := x i + ∑ j∈Z,w j i
  have value (f : (ℤ×ℤ) → ℤ) (hf : ∀ j,f (Q j)=∑ i,w j i*f (P i))
      (h : (∑ i,x i*f (P i))+(∑ j∈Z,f (Q j))=0) : ∑ i,t i*f (P i)=0 := by
    simp only [t,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Z)]
    simp_rw [←hf]
    exact h
  have zx:=value Prod.fst (fun j => (lift j).2.2.1) sx
  have zy:=value Prod.snd (fun j => (lift j).2.2.2) sy
  have zero : cost_three_block_value P t=0 := by
    rw [Fin.sum_univ_three] at zx zy;exact Prod.ext zx zy
  obtain ⟨k,hk⟩:=cost_cofactor_multiple P t (pos 2) prim zero
  have adj : (∑ i,x i)+Z.card+(∑ j∈Z,(r j-1))=k*W := by
    have u : ∑ i,t i=∑ i,k*C i:=Finset.sum_congr rfl (fun i _=>hk i)
    dsimp only [t] at u
    rw [Finset.sum_add_distrib,Finset.sum_comm,←Finset.mul_sum] at u
    rw [Finset.sum_sub_distrib]
    simp only [r,Finset.sum_const,nsmul_eq_mul,mul_one,W]
    linarith only [u]
  have lower (j) : 0≤r j-1:=by have:=live j;omega
  have wp : 0≤W := Finset.sum_nonneg fun i _ => (pos i).le
  by_cases kp : k≤0
  · have h:=mul_nonpos_of_nonpos_of_nonneg kp wp
    have lo : 0≤∑ j∈Z,(r j-1):=Finset.sum_nonneg fun j _ => lower j
    left;omega
  · have h:=le_mul_of_one_le_left wp (show 1≤k by omega)
    have hi : ∑ j∈Z,(r j-1)≤∑ j,(r j-1) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => lower j)
    right;omega
