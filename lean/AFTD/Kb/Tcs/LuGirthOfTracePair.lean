import AFTD.Prelude
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.LuTraceDegreeFilter
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_girth_of_trace_pair

Topic: graphs   Node: b0c1314a64ad

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Coupled half-prefix test for the prime layer in both parities.

Over a finite field of odd order let n≥5 and k≥2 with k+4=2n or k+5=2n. Put e=n mod 2, h=floor(n/2), c=1−e, m=h−c. Take x of full degree in a degree m extension, w dual to x^(m−1), K nonzero and x^e y(x^h−y)=K. Set z=0 for odd n and z²=−K for even n. If the first floor((n−2)/2) Hankel tests in LUMoment.regular succeed for (y,z) and for (x^h−y,−z), then the Lambda graph in dimension k has girth 2n.
-/

namespace LUMoment
open Polynomial Finset Classical LUCount LUPoly LUCurve LUExact LUFlag LUMark
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x y v w : E} {z K : F} {m a b r s n : ℕ} {D Z U : F[X]}

lemma reverse (hK : K≠0) (h : D ∣ Z*U-C K) (hy : y*v=algebraMap F E K)
    (p : passes m r D Z x y) (q : passes m s D U x v) (hr : D.natDegree+m≤ r+s+1) :
    passes m (D.natDegree+m) D Z x y := by
  refine ⟨le_rfl,?_⟩
  intro a b ab _ f g hf hg div ev
  by_cases u : b≤ r
  · exact p.2 _ _ ab u _ _ hf hg div ev
  have hs : a≤ s := by omega
  have small : Low (C K*g) b := fun i hi => by rw [coeff_C_mul,hg _ hi,mul_zero]
  have dv : D ∣ C K*g-U*f := by
    have t := dvd_add (dvd_mul_of_dvd_left h g) (dvd_mul_of_dvd_right div U)
    apply dvd_neg.mp
    convert t using 1
    ring
  have e : aeval x (C K*g)=v*aeval x f := by
    rw [map_mul,aeval_C,←hy,ev]
    ring
  obtain ⟨g0,f0⟩ := q.2 b a (by omega) hs _ _ small hf dv e
  exact ⟨f0,(mul_eq_zero.mp g0).resolve_left (C_ne_zero.mpr hK)⟩

lemma shorter (h : passes m r D Z x y) (hr : s≤ r) : passes m s D Z x y :=
  ⟨hr.trans h.1,fun a b ab hb => h.2 _ _ ab (hb.trans hr)⟩

def origin (n : ℕ) (K z : F) : Prop :=
  (n%2=1 → z=0) ∧ (n%2=0 → z*z= -K)

lemma two (hK : K≠0) (hn : 5≤ n) (hm : m=compressedWidth n)
    (hz : origin n K z)
    (hy : x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K)
    (p : passes m (((n-2)/2+1)/2) (X^LUCount.c n) (C z) x y)
    (q : passes m ((n-2)/2/2) 1 (X^(n%2)*C z) x (x^(n%2)*y))
    (p' : passes m (((n-2)/2+1)/2) (X^LUCount.c n) (C (-z)) x (x^(n/2)-y))
    (q' : passes m ((n-2)/2/2) 1 (X^(n%2)*C (-z)) x (x^(n%2)*(x^(n/2)-y))) :
    passes m (n/2) (X^LUCount.c n) (C z) x y ∧
    passes m ((n-1)/2) 1 (X^(n%2)*C z) x (x^(n%2)*y) := by
  have hc : LUCount.c n=1-n%2 := rfl
  change m=n/2-LUCount.c n at hm
  rcases (show n%2=0 ∨ n%2=1 by omega) with a|a
  · have d : C z*C (-z)-C K=0 := by
      rw [←map_mul,mul_neg,hz.2 a,neg_neg,sub_self]
    simp only [a,pow_zero,one_mul] at hy q q' ⊢
    constructor
    · apply shorter (reverse hK (show X^LUCount.c n ∣ C z*C (-z)-C K by rw [d];exact dvd_zero _)
        hy p p' (by rw [natDegree_X_pow];omega))
      rw [natDegree_X_pow];omega
    · apply shorter (reverse hK (one_dvd _) hy q q' (by rw [natDegree_one];omega))
      rw [natDegree_one];omega
  · have e : LUCount.c n=0 := by omega
    simp only [e,pow_zero] at p p' ⊢
    constructor
    · have v : y*(x^(n%2)*(x^(n/2)-y))=algebraMap F E K := by rw [←hy];ring
      apply shorter (reverse hK (one_dvd _) v p q' (by rw [natDegree_one];omega))
      rw [natDegree_one];omega
    · apply shorter (reverse hK (one_dvd _) hy q p' (by rw [natDegree_one];omega))
      rw [natDegree_one];omega

lemma base (hn : 5≤ n) (hz : origin n K z) :
    C z ∈ solutions n K (X^LUCount.c n*1) := by
  rw [mul_one]
  have hc : LUCount.c n=1-n%2 := rfl
  rcases (show n%2=0 ∨ n%2=1 by omega) with a|a
  · rw [show LUCount.c n=1 by omega,pow_one]
    apply (mem_sol X_ne_zero).mpr
    constructor
    · rw [degree_X]
      exact degree_C_le.trans_lt (by norm_num)
    · rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp [H,a,show n/2≠0 by omega,hz.2 a]
  · rw [show LUCount.c n=0 by omega,pow_zero,hz.1 a,map_zero]
    exact (mem_sol one_ne_zero).mpr ⟨by simp,one_dvd _⟩

end
end LUMoment

open Polynomial LUCount Finset Classical LUMark LUPoly LUShift LUEdge LUFlag LUMoment in
theorem lu_girth_of_trace_pair {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (h2 : (2:F)≠0) {n k : ℕ} (hn : 5≤ n) (hk : 2≤k)
    (hkn : k+4=2*n ∨ k+5=2*n) {K z : F} (hK : K≠0) {x w y : E}
    (he : Module.finrank F E=compressedWidth n) (hd : (minpoly F x).natDegree=compressedWidth n)
    (hx : x≠0) (h : Dual F (compressedWidth n) x w)
    (hz : origin n K z) (hy : x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K)
    (lo : regular (moment F x w (sample n x y z)) ((n-2)/2))
    (hi : regular (moment F x w (sample n x (x^(n/2)-y) (-z))) ((n-2)/2)) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
  classical
  let m := compressedWidth n
  have hm : 2≤ m := by unfold m compressedWidth LUCount.c;omega
  have b : (n-2)/2+1 ≤ compressedWidth n + LUCount.c n := by
    unfold compressedWidth LUCount.c
    omega
  obtain ⟨p,q⟩ := (lu_trace_hankel_prefix he hd hx h b hz.1).mpr lo
  obtain ⟨p',q'⟩ := (lu_trace_hankel_prefix (z:=-z) he hd hx h b
    (fun e => by rw [hz.1 e,neg_zero])).mpr hi
  have t := LUMoment.two hK hn rfl hz hy p q p' q'
  rw [←show (n-1+1)/2=n/2 by omega] at t
  have a : (C z,y) ∈ fibre n m (n-1) K 1 x := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨LUMoment.base hn hz,mem_univ _⟩,hy,?_⟩
    simpa only [mul_one] using t
  have pos := card_pos.mpr (show (fibre n m (n-1) K 1 x).Nonempty from ⟨_,a⟩)
  rw [←lu_prime_prefix_fibre he hm (one_ne_zero : (1:F[X])≠0) (by rw [natDegree_one];omega)
    hd,one_mul] at pos
  obtain ⟨Y,u⟩ := card_pos.mp pos
  have mon := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)
  obtain ⟨st,t,b⟩ := cut_pack (by omega : 3≤ n) (mem_mons.mpr ⟨mon,hd⟩) u
  have free : Free (pack n (minpoly F x,Y)).1 (pack n (minpoly F x,Y)).2 (n-1) := by
    intro i j ij
    exact t.2 i j (ij.trans b.symm) (by omega)
  obtain ⟨w,⟨hw,h0,d,hz,ht⟩,_⟩ := of_free h2 hK (by omega : 3≤ n) st b free (one_ne_zero : (1:F)≠0)
  rw [←hw] at ht hkn ⊢
  exact lu_trace_girth w d hz h0 (by rw [ht];exact dvd_mul_left _ _) k hk hkn
