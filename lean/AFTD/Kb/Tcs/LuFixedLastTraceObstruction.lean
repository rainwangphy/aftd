import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup

/-!
# lu_fixed_last_trace_obstruction

Topic: graphs   Node: ea19332b5aaa

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65028, 65066.

At length four over F5 with the last weight fixed to one and all weights nonzero, neither (1,1) nor (2,3) occurs as the first two nonconstant trace coefficients. Thus three free sites do not always suffice for two matching slots, even with no zero on the boundary.
-/

set_option maxHeartbeats 1700000
local instance luFixedNatFive : Fact (Nat.Prime 5) := ⟨by decide⟩

open LUPhase Polynomial in
theorem lu_fixed_last_trace_obstruction (a b c : ZMod 5) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    let P := cycle [a,b,c,1]
    (P.coeff 1,P.coeff 2) ≠ (1,1) ∧ (P.coeff 1,P.coeff 2) ≠ (2,3) := by
  intro P
  have eq : P=1+X*C (a+b+c+1)+X^2*C (a*c+b) := by
    simp only [P,cycle,block,mul_one,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      e00,e01,e10,e11,map_one,map_add,map_mul]
    ring
  have chk : ∀ i j k : ZMod 5, i≠0 → j≠0 → k≠0 →
      (i+j+k+1,i*k+j) ≠ (1,1) ∧ (i+j+k+1,i*k+j) ≠ (2,3) := by decide +kernel
  have u : P.coeff 1=a+b+c+1 := by rw [eq];simp [coeff_X_pow_mul',coeff_C,coeff_one]
  have v : P.coeff 2=a*c+b := by rw [eq];simp [coeff_X_pow_mul',coeff_C,coeff_one]
  rw [u,v]
  exact chk a b c ha hb hc
