import AFTD.Prelude
import AFTD.Kb.Tcs.LuTraceDegreeFilter
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuExactSplitWindows

/-!
# lu_even_trace_choice

Topic: graphs   Node: 8d2887d58dae

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Both first pivots at a soluble prime in even length.

Let x≠0 have full degree m>0 in a finite extension E/F of odd characteristic, and w be dual to x^(m−1). Unless Norm(x)Tr(x) equals 2 or −2, for every y in E one sign z=±1 makes Tr(w(y−z)/x) and Tr(w(x^(m+1)−y+z)/x) both nonzero.
-/

namespace LUMoment
open Polynomial Finset Classical LUCount LUPoly LUCurve LUExact LUFlag LUMark
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x y w : E} {m n : ℕ}

lemma values (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    (hm : 0< m) (hx : x≠0) (h : Dual F m x w) :
    Algebra.trace F E (w*x^m)=Algebra.trace F E x ∧
    Algebra.trace F E (w/x)*Algebra.norm F x= -((-1:F)^m) := by
  let P := minpoly F x
  have hi := Algebra.IsIntegral.isIntegral (R:=F) x
  have ha : Algebra.adjoin F ({x}:Set E)=⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact top_unique fun u _ => LUCount.realize F x (hd.trans he.symm) u
  have ht := (PowerBasis.ofAdjoinEqTop hi ha).trace_gen_eq_nextCoeff_minpoly
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (PowerBasis.ofAdjoinEqTop hi ha)
  rw [PowerBasis.ofAdjoinEqTop_gen,nextCoeff_of_natDegree_pos (hd.symm ▸ hm),hd] at ht
  rw [PowerBasis.ofAdjoinEqTop_gen,PowerBasis.ofAdjoinEqTop_dim,hd] at hn
  have pc : P.coeff m=1 := hd ▸ (show P.coeff P.natDegree=1 from minpoly.monic hi)
  have v : aeval x P=0 := minpoly.aeval F x
  have lo : Low P (m+1) := low_of_deg (show (minpoly F x).natDegree< m+1 by omega)
  constructor
  · have a : Low (X^m-P) m := by
      intro i j
      rw [coeff_sub,coeff_X_pow]
      rcases j.eq_or_lt with e|e
      · subst i;simp [pc]
      · simp [e.ne,e.ne',lo i e]
    have r := h _ a
    rw [map_sub,map_pow,aeval_X,v,sub_zero,coeff_sub,coeff_X_pow,if_neg (by omega),
        zero_sub] at r
    exact r.trans ht.symm
  · have d : Low P.divX m := fun i hi => by
      rw [coeff_divX];exact lo _ (by omega)
    have r := h _ d
    rw [coeff_divX,show m-1+1=m by omega,pc] at r
    have e := congrArg (aeval x) (X_mul_divX_add P)
    rw [map_add,map_mul,aeval_X,aeval_C,v,add_eq_zero_iff_eq_neg] at e
    have t : w*aeval x P.divX= - (P.coeff 0) • (w/x) := by
      rw [Algebra.smul_def,map_neg,←e]
      field_simp
    rw [t,map_smul,smul_eq_mul] at r
    rw [hn]
    change Algebra.trace F E (w/x) * ((-1:F)^m * P.coeff 0) = _
    linear_combination -((-1:F)^m)*r

lemma signs (h2 : (2:F)≠0) {a t d : F} (hd : d≠0) (h : t≠2*d) (h' : t≠-(2*d)) :
    ∃ z : F, (z=1 ∨ z= -1) ∧ a-z*d≠0 ∧ t-(a-z*d)≠0 := by
  by_cases l : a-d≠0 ∧ t-(a-d)≠0
  · exact ⟨1,.inl rfl,by simpa using l⟩
  refine ⟨-1,.inr rfl,?_⟩
  simp only [neg_mul,one_mul,sub_neg_eq_add]
  have v := mul_ne_zero h2 hd
  by_contra! r
  push Not at l
  by_cases u : a-d=0
  · by_cases w : a+d=0
    · exact v (by linear_combination w-u)
    · exact h (by linear_combination r w+u)
  · by_cases w : a+d=0
    · exact h' (by linear_combination l u+w)
    · exact v (by linear_combination l u-r w)

end
end LUMoment

open Polynomial LUMoment in
theorem lu_even_trace_choice {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {x w : E} {m : ℕ} (he : Module.finrank F E=m)
    (hd : (minpoly F x).natDegree=m) (hm : 0< m) (hx : x≠0)
    (h2 : (2:F)≠0) (h : Dual F m x w)
    (a : Algebra.norm F x * Algebra.trace F E x ≠ 2)
    (b : Algebra.norm F x * Algebra.trace F E x ≠ -2) (y : E) :
    ∃ z : F, (z=1 ∨ z= -1) ∧
      Algebra.trace F E (w*((y-algebraMap F E z)/x))≠0 ∧
      Algebra.trace F E (w*((x^(m+1)-y+algebraMap F E z)/x))≠0 := by
  obtain ⟨ht,hn⟩ := values he hd hm hx h
  have d : Algebra.trace F E (w/x) ≠ 0 :=
    left_ne_zero_of_mul (hn.trans_ne (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))
  have sign : Algebra.trace F E (w/x)*Algebra.norm F x=1 ∨
      Algebra.trace F E (w/x)*Algebra.norm F x= -1 := by
    rw [hn]
    rcases neg_one_pow_eq_or F m with h|h <;> simp [h]
  have l : Algebra.trace F E x≠2*Algebra.trace F E (w/x) := by
    intro e
    rcases sign with s|s
    · exact a (by rw [e];linear_combination 2*s)
    · exact b (by rw [e];linear_combination 2*s)
  have r : Algebra.trace F E x≠ -(2*Algebra.trace F E (w/x)) := by
    intro e
    rcases sign with s|s
    · exact b (by rw [e];linear_combination -2*s)
    · exact a (by rw [e];linear_combination -2*s)
  obtain ⟨z,hz,t,u⟩ := signs (a:=Algebra.trace F E (w*y/x)) h2 d l r
  have eq : Algebra.trace F E (w*((y-algebraMap F E z)/x)) =
      Algebra.trace F E (w*y/x) - z*Algebra.trace F E (w/x) := by
    rw [show w*((y-algebraMap F E z)/x) = w*y/x-z • (w/x) by
      rw [Algebra.smul_def];ring,map_sub,map_smul,smul_eq_mul]
  have eq' : w*((x^(m+1)-y+algebraMap F E z)/x)=w*x^m-w*((y-algebraMap F E z)/x) := by
    rw [pow_succ]
    field_simp
    ring
  exact ⟨z,hz,eq.trans_ne t,by rw [eq',map_sub,ht,eq];exact u⟩
