import AFTD.Prelude
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuQuadraticSieveData

/-!
# lu_split_reversal

Topic: graphs   Node: c190f1f5fb70

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Dual prefixes and exact cofactor counts for the odd-field girth criterion.

For B dividing PQ−K with K nonzero, the full split test at P is equivalent to the first r splits at P and the first s at Q, provided r,s≤deg B and r+s+1≥deg B.
-/

namespace LUGlue
open Polynomial LUCount LUPoly LUCurve LUGap
variable {F : Type} [Field F] {K : F} {B P Q : F[X]} {i j r : ℕ}

lemma dual (hk : K≠0) (h : B ∣ P*Q-C K) (a : splitTest B Q r) (ij : i+j=B.natDegree)
    (le : i≤r) (f g : F[X]) (hf : Low f i) (hg : Low g j) (d : B ∣ f-P*g) :
    f=0 ∧ g=0 := by
  have small : Low (C K*g) j := fun l hl => by rw [coeff_C_mul,hg _ hl,mul_zero]
  have dv : B ∣ C K*g-Q*f := by
    have t := dvd_add (dvd_mul_of_dvd_left h g) (dvd_mul_of_dvd_right d Q)
    apply dvd_neg.mp
    convert t using 1
    ring
  obtain ⟨g0,f0⟩ := a.2 j i (by omega) le _ _ small hf dv
  exact ⟨f0,(mul_eq_zero.mp g0).resolve_left (C_ne_zero.mpr hk)⟩

end LUGlue

open Polynomial LUCount LUPoly LUCurve LUGap in
theorem lu_split_reversal {F : Type} [Field F] {K : F} (hk : K≠0)
    {B P Q : F[X]} (h : B ∣ P*Q-C K) {r s : ℕ}
    (hr : r≤B.natDegree) (hs : s≤B.natDegree) (hd : B.natDegree ≤ r+s+1) :
    splitTest B P B.natDegree ↔ splitTest B P r ∧ splitTest B Q s := by
  constructor
  · intro a
    refine ⟨⟨hr,fun i j ij le => a.2 i j ij (le.trans hr)⟩,hs,?_⟩
    intro i j ij _
    rw [mul_comm P] at h
    exact LUGlue.dual hk h a ij (by omega)
  rintro ⟨a,b⟩
  refine ⟨le_rfl,?_⟩
  intro i j ij _
  by_cases u : j≤r
  · exact a.2 i j ij u
  exact LUGlue.dual hk h b ij (by omega)
