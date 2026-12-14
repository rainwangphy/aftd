import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuInterpolationData

/-!
# lu_shift_degree_gap

Topic: graphs   Node: 33f3043716d5

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

For n,K and a state B,P over any field with K nonzero, suppose the first degree at times zero through j is n−1, where j ≤ n−2. Let d be that degree at time j+1 and u the degree of the remainder of X^n−P modulo B. Then either d=j+1 and u=j, or n+j ≤ d+u.
-/

namespace LUGap
open Polynomial LUShift LUCurve
variable {F : Type} [Field F] {n j : ℕ} {K : F} {B P : F[X]}

lemma inv_rel (h : State n K B P) : B ∣ C K-P*((X^n-P)%B) := by
  obtain ⟨z,hz⟩ := h.divides
  unfold LUShift.N at hz
  refine ⟨P*((X^n-P)/B)-z,?_⟩
  linear_combination -hz - P*(EuclideanDomain.div_add_mod (X^n-P) B)

lemma inv_eq {f g : F[X]} (h : State n K B P) (rel : B ∣ f-P*g)
    (lf : f.natDegree+((X^n-P)%B).natDegree < B.natDegree)
    (lg : g.natDegree < B.natDegree) :
    f*((X^n-P)%B)=C K*g := by
  let Q := (X^n-P)%B
  obtain ⟨a,ha⟩ := inv_rel h
  obtain ⟨b,hb⟩ := rel
  have dv : B ∣ f*Q-C K*g := by
    change C K-P*Q=B*a at ha
    exact ⟨b*Q-a*g,by linear_combination Q*hb - g*ha⟩
  by_contra ne
  have hd := natDegree_le_of_dvd dv (sub_ne_zero.mpr ne)
  have lt : (f*Q-C K*g).natDegree < B.natDegree :=
    (natDegree_sub_le ..).trans_lt (max_lt (natDegree_mul_le.trans_lt lf)
      ((natDegree_C_mul_le ..).trans_lt lg))
  exact lt.not_ge hd
end LUGap

open Polynomial LUShift LUCurve in
theorem lu_shift_degree_gap {F : Type} [Field F] {n j : ℕ} {K : F} {B P : F[X]}
    (hk : K ≠ 0) (h : State n K B P) (hj : j ≤ n-2)
    (run : ∀ i ≤ j, ((shift n K)^[i] (B,P)).1.natDegree=n-1) :
    let d := ((shift n K)^[j+1] (B,P)).1.natDegree
    let u := ((X^n-P)%B).natDegree
    (d=j+1 ∧ u=j) ∨ n+j ≤ d+u := by
  dsimp only
  have hb : B.natDegree=n-1 := run 0 (Nat.zero_le _)
  obtain ⟨f,g,hf,hg,rel,df,dg⟩ := LUGap.pull h hk hj run
  by_cases small : f.natDegree+((X^n-P)%B).natDegree < B.natDegree
  · have eq := LUGap.inv_eq h rel small (by omega)
    have sz := congrArg natDegree eq
    rw [natDegree_mul hf (h.flip.ne hk),natDegree_C_mul hk] at sz
    have le : j ≤ ((X^n-P)%B).natDegree := by
      by_contra! bad
      have t := part hk (n-1-j) j (by omega) (by omega) h run (C K) ((X^n-P)%B)
        (low_of_deg (by rw [natDegree_C];omega)) (low_of_deg bad) (LUGap.inv_rel h)
      exact C_ne_zero.mpr hk t.1
    exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (by omega)
