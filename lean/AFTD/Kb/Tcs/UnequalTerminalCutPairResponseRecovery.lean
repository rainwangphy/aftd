import AFTD.Prelude

/-!
# unequal_terminal_cut_pair_response_recovery

Topic: graphs   Node: 7ded52fca57f

Provenance: helper lemma. Cut-pair step for the nearest-terminal rank route to arXiv:2612.02091v1, Conjecture 4.4. The first additional terminal detects crossing pairs when their distances identify the split.

Over a characteristic-zero integral domain, take polynomials A and B with positive unequal degrees, B of smaller degree, and any marked polynomials M and N. If MB+NA has degree below the degree of A, and MB′+NA′ is zero, then M and N are both zero. The first condition needs only the high coefficients of the ordinary cross-side response.
-/

open Polynomial
namespace TerminalPairCut

theorem leading_bracket {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (A B : R[X]) (hB : 0 < B.natDegree) (h : B.natDegree < A.natDegree) :
    A.natDegree + (B.natDegree-1) ≤ (A*B.derivative-A.derivative*B).natDegree ∧
      A*B.derivative-A.derivative*B ≠ 0 := by
  have hA : 0 < A.natDegree := hB.trans h
  have a : A ≠ 0 := fun hz => by simp [hz] at hA
  have b : B ≠ 0 := fun hz => by simp [hz] at hB
  let k := A.natDegree + (B.natDegree-1)
  have eq₁ : k=A.natDegree+B.derivative.natDegree := by simp [k]
  have eq₂ : k=A.derivative.natDegree+B.natDegree := by
    simp only [k,natDegree_derivative]; omega
  have co : (A*B.derivative-A.derivative*B).coeff k =
      A.leadingCoeff*B.leadingCoeff*((B.natDegree : R)-(A.natDegree : R)) := by
    rw [coeff_sub,eq₁,coeff_mul_degree_add_degree,←eq₁,eq₂,coeff_mul_degree_add_degree]
    simp only [leadingCoeff_derivative]; ring
  have hc : (A*B.derivative-A.derivative*B).coeff k ≠ 0 := by
    rw [co]
    apply mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr a) (leadingCoeff_ne_zero.mpr b))
    exact sub_ne_zero.mpr (by exact_mod_cast h.ne)
  exact ⟨le_natDegree_of_ne_zero hc,fun hz => hc (by rw [hz,coeff_zero])⟩

end TerminalPairCut

open Polynomial TerminalPairCut in
theorem unequal_terminal_cut_pair_response_recovery {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R] (A B M N : R[X])
    (hB : 0 < B.natDegree) (h : B.natDegree < A.natDegree)
    (hlarge : (M*B+N*A).natDegree < A.natDegree)
    (hpair : M*B.derivative+N*A.derivative=0) :
    M=0 ∧ N=0 := by
  have ⟨bound,nonzero⟩ := leading_bracket A B hB h
  have eqn : N*(A*B.derivative-A.derivative*B) = (M*B+N*A)*B.derivative := by
    linear_combination -B * hpair
  have hn : N=0 := by
    by_contra nz
    have deg := congrArg Polynomial.natDegree eqn
    rw [natDegree_mul nz nonzero] at deg
    have upper := natDegree_mul_le (p := M*B+N*A) (q := B.derivative)
    rw [natDegree_derivative] at upper
    omega
  have hd : B.derivative ≠ 0 := derivative_ne_zero.mpr hB.ne'
  rw [hn,zero_mul,add_zero] at hpair
  exact ⟨(mul_eq_zero.mp hpair).resolve_right hd,hn⟩
