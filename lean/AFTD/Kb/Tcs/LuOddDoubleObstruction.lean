import AFTD.Prelude
import AFTD.Kb.Tcs.LuPowerReflection

/-!
# lu_odd_double_obstruction

Topic: graphs   Node: ff13843c8eec

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65080.

Over F5 there is no pure trace pair of (1,b,c,z) and (h,α,b,c,βz) with all weights nonzero and α+β=αβ. Thus one cannot always obtain the adjacent lengths needed by a doubling based on inserting a single new vertex and rescaling two weights by factors with reciprocal sum one.
-/

set_option maxHeartbeats 2000000
local instance luDoubleNatFive : Fact (Nat.Prime 5) := ⟨by decide⟩
namespace LUDouble
open LUEnds Matrix Polynomial
lemma four (b c z : ZMod 5) :
    (prod X C [1,b,c,z]).trace=X^4-X^2*C (1+b+c+z)+C (c+b*z) := by
  simp [prod,trace_fin_two,gen,Matrix.mul_apply,Fin.sum_univ_two]
  ring
lemma five (b c z h α β : ZMod 5) :
    (prod X C [h,α,b,c,β*z]).trace=X^5-X^3*C (α+b+c+β*z+h)+X*C (α*c+β*z*(α+b)+h*(b+c)) := by
  simp [prod,trace_fin_two,gen,Matrix.mul_apply,Fin.sum_univ_two]
  ring
end LUDouble

open LUEnds Polynomial in
theorem lu_odd_double_obstruction {b c z h α β : ZMod 5}
    (hb : b≠0) (hc : c≠0) (hz : z≠0) (hh : h≠0) (ha : α≠0) (eq : α+β=α*β)
    (hu : (prod X C [1,b,c,z]).trace=X^4) :
    (prod X C [h,α,b,c,β*z]).trace≠X^5 := by
  intro hv
  rw [LUDouble.four] at hu
  rw [LUDouble.five] at hv
  have h1 := congrArg (fun p : (ZMod 5)[X] => p.coeff 2) hu
  have h2 := congrArg (fun p : (ZMod 5)[X] => p.coeff 0) hu
  have h3 := congrArg (fun p : (ZMod 5)[X] => p.coeff 3) hv
  have h4 := congrArg (fun p : (ZMod 5)[X] => p.coeff 1) hv
  simp [coeff_X_pow,coeff_X_pow_mul',coeff_C_mul,coeff_C] at h1 h2 h3 h4
  have rest : (C β * C z * (C α+C b)).coeff 2=0 := by
    rw [←map_mul,←map_add,←map_mul,coeff_C];simp
  rw [rest,add_zero] at h3
  have ze : z= -(1+b+c) := by linear_combination -h1
  have he : h= -(α+b+c+β*z) := by linear_combination -h3
  subst z h
  have chk : ∀ b c α β : ZMod 5,
      b≠0 → c≠0 → -(1+b+c)≠0 → α≠0 → α+β=α*β → c+b*(-(1+b+c))=0 →
      let z := -(1+b+c)
      let h := -(α+b+c+β*z)
      h≠0 → α*c+β*z*(α+b)+h*(b+c)≠0 := by decide +kernel
  exact chk _ _ _ _ hb hc hz ha eq h2 hh h4
