import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicOrthogonalDoubling
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedNonzero
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_remainders

Topic: elementary_number_theory   Node: 40b9c587eac4

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1. A polynomial modification of the moment sequence, compare https://doi.org/10.1007/s11139-021-00514-8. Here the order-one determinant vanishes and the proof uses only the unshifted determinants from order two onward.

Let n≥2 and d be natural numbers. Let r be a monic rational polynomial of degree d. Define the ith row functional on polynomials by summing the coefficient of each power l times s(i+l) for the diatomic sequence s. Take d rational polynomials P_j, indexed from zero, of degrees n+j whose first n+j row evaluations vanish. The Hankel determinant of order n of the sequence of row evaluations of r vanishes if and only if the determinant of the d by d matrix with column j the coefficients in ascending order of P_j modulo r vanishes.
-/

namespace DiatomicJet
open Polynomial LUMoment DiatomicBlocks
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false
variable {n d : ℕ}
def matrix (r : Poly) (P : Fin d → Poly) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => (P j %ₘ r).coeff i.val

def lin (P : Fin d → Poly) (v : Fin d → ℚ) : Poly := ∑ j, C (v j)*P j

lemma rowProd (i : ℕ) (r p : Poly) :
    row i (r*p) = sum (fun j => row (i+j) r) p := by
  have Xstep (j i : ℕ) : row i (X^j*r) = row (i+j) r := by
    induction j generalizing i with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc,times,ih,show i+1+j=i+(j+1) by omega]
  induction p using Polynomial.induction_on' with
  | add p q h g => rw [mul_add,map_add,h,g,map_add]
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial,mul_comm,mul_assoc,term]
    change sum _ _ = _
    rw [scale]
    change a * row i (X^j*r) = _
    rw [Xstep,mul_comm]

lemma toPoly (hn : 2≤n) (r : Poly) (h : (hankel (fun i=>row i r) 0 n).det=0) :
    ∃ p : Poly, p≠0 ∧ p.natDegree<n ∧ ∀ i<n,row i (r*p)=0 := by
  obtain ⟨v,hv,e⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨ofFn n v,fun z=>hv (injective_ofFn _ (z.trans (ofFn_zero n).symm)),
    ofFn_natDegree_lt (by omega) v,?_⟩
  intro i hi
  rw [rowProd,ofFn_eq_sum_monomial,map_sum]
  simp only [←C_mul_X_pow_eq_monomial,term]
  simpa [Matrix.mulVec,dotProduct,hankel] using congrFun e ⟨i,hi⟩

lemma degLin (hn : 2≤n) (P : Fin d → Poly) (hp : ∀ j,orth (n+j.val) (P j))
    (v : Fin d → ℚ) : (lin P v).natDegree<n+d := by
  rw [Nat.lt_iff_le_pred (by omega),natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [lin,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [(hp j).1];omega),mul_zero]

lemma separateLin (hn : 2≤n) (P : Fin d → Poly) (hp : ∀ j,orth (n+j.val) (P j))
    (v : Fin d → ℚ) (h : lin P v=0) : v=0 := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    let Q : Fin d → Poly := fun j => P j.castSucc
    let u : Fin d → ℚ := fun j => v j.castSucc
    have hq : ∀ j,orth (n+j.val) (Q j) := fun j => hp j.castSucc
    have hd := degLin hn Q hq u
    rw [lin,Fin.sum_univ_castSucc] at h
    change lin Q u + C (v (Fin.last d)) * P (Fin.last d) = 0 at h
    have hl : (P (Fin.last d)).natDegree=n+d := (hp _).1
    have hz : P (Fin.last d)≠0 := by intro z;rw [z,natDegree_zero] at hl;omega
    have ht : (P (Fin.last d)).coeff (n+d)≠0 := by
      rw [←hl]; exact leadingCoeff_ne_zero.mpr hz
    have e:=congrArg (fun p : Poly => p.coeff (n+d)) h
    simp only [coeff_add,coeff_eq_zero_of_natDegree_lt hd,coeff_C_mul,coeff_zero,zero_add] at e
    have hv := (mul_eq_zero.mp e).resolve_right ht
    rw [hv,map_zero,zero_mul,add_zero] at h
    have hu:=ih Q hq u h
    funext j
    exact Fin.lastCases hv (fun i => congrFun hu i) j

lemma expandLin (hn : 2≤n) (P : Fin d → Poly) (hp : ∀ j,orth (n+j.val) (P j))
    (p : Poly) (h : p.natDegree<n+d) (e : ∀ i<n,row i p=0) :
    ∃ v : Fin d → ℚ, lin P v=p := by
  induction d generalizing p with
  | zero =>
    have z:=vanish (stern_diatomic_unshifted_nonzero n hn) p (by omega) e
    exact ⟨0,by simp [lin,z]⟩
  | succ d ih =>
    let q := P (Fin.last d)
    let c := p.coeff (n+d)/q.coeff (n+d)
    have hl : q.natDegree=n+d := (hp _).1
    have hz : q≠0 := by intro z;rw [z,natDegree_zero] at hl;omega
    have ht : q.coeff (n+d)≠0 := by rw [←hl]; exact leadingCoeff_ne_zero.mpr hz
    have hd : (p-C c*q).natDegree<n+d := by
      rw [Nat.lt_iff_le_pred (by omega),natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_sub,coeff_C_mul]
      by_cases he : k=n+d
      · rw [he,show c*q.coeff (n+d)=p.coeff (n+d) from div_mul_cancel₀ _ ht,sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<k),mul_zero,sub_self]
    have he : ∀ i<n,row i (p-C c*q)=0 := by
      intro i hi
      have hq : row i q=0 := (hp _).2 i (by omega)
      rw [map_sub,e i hi]
      unfold row at *
      rw [scale,hq,mul_zero,sub_self]
    obtain ⟨u,hu⟩:=ih (fun j => P j.castSucc) (fun j=>hp j.castSucc) _ hd he
    refine ⟨Fin.lastCases c u,?_⟩
    rw [lin,Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
    change lin (fun j : Fin d => P j.castSucc) u+C c*q=p
    rw [hu,sub_add_cancel]

lemma remLin (r : Poly) (hr : r.Monic) (dr : r.natDegree=d)
    (P : Fin d → Poly) (v : Fin d → ℚ) :
    (matrix r P).mulVec v=0 ↔ r ∣ lin P v := by
  let Q := fun j => P j %ₘ r
  have eq : r ∣ lin Q v - lin P v := by
    rw [lin,lin,←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _
  have co (i : Fin d) : (lin Q v).coeff i.val = ((matrix r P).mulVec v) i := by
    simp only [lin,finsetSum_coeff,coeff_C_mul,Matrix.mulVec,dotProduct,matrix,Matrix.of_apply,Q]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro h
    have z : lin Q v=0 := by
      ext i
      rw [coeff_zero]
      by_cases hi : i<d
      · exact (co ⟨i,hi⟩).trans (congrFun h _)
      rw [lin,finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      by_cases he : r=1
      · simp [Q,he]
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by
        have := natDegree_modByMonic_lt (P j) hr he;unfold Q;omega),mul_zero]
    rwa [z,zero_sub,dvd_neg] at eq
  intro h
  have dvd : r ∣ lin Q v := by simpa using dvd_add eq h
  have z : lin Q v=0 := by
    by_contra hn
    have hd:=natDegree_le_of_dvd dvd hn
    have hc:=leadingCoeff_ne_zero.mpr hn
    apply hc
    rw [leadingCoeff]
    generalize (lin Q v).natDegree=k at hd ⊢
    rw [lin,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : r=1
    · simp [Q,he]
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hr he).trans_le hd),mul_zero]
  funext i
  rw [←co,z,coeff_zero]
  rfl

end
end DiatomicJet

theorem stern_diatomic_filtered_remainders (n d : ℕ) (hn : 2≤n)
    (r : DiatomicJet.Poly) (hr : r.Monic) (dr : r.natDegree=d)
    (P : Fin d → DiatomicJet.Poly) (hp : ∀ j,DiatomicJet.orth (n+j.val) (P j)) :
    (LUMoment.hankel (fun i=>DiatomicJet.row i r) 0 n).det=0 ↔
      (DiatomicJet.matrix r P).det=0 := by
  open DiatomicJet Polynomial in
    rw [←Matrix.exists_mulVec_eq_zero_iff (M:=matrix r P)]
    constructor
    · intro h
      obtain ⟨p,hp0,hd,he⟩:=toPoly hn r h
      obtain ⟨v,hv⟩:=expandLin hn P hp (r*p) (natDegree_mul_le.trans_lt (by omega)) he
      refine ⟨v,?_,(remLin r hr dr P v).mpr (hv.symm ▸ dvd_mul_right r p)⟩
      intro hz
      rw [hz,show lin P 0=0 by simp [lin]] at hv
      exact mul_ne_zero hr.ne_zero hp0 hv.symm
    rintro ⟨v,hv,h⟩
    obtain ⟨p,e⟩:=(remLin r hr dr P v).mp h
    have hz : p≠0 := fun z => hv (separateLin hn P hp v (by rw [e,z,mul_zero]))
    have hd:=degLin hn P hp v
    rw [e,natDegree_mul hr.ne_zero hz] at hd
    by_contra ne
    apply hz
    apply vanish ne p (by omega)
    intro i hi
    rw [←rowProd,←e,lin,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hj:=(hp j).2 i (by omega)
    unfold row at *
    rw [scale,hj,mul_zero]
