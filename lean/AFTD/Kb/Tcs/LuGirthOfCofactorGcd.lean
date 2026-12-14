import AFTD.Prelude
import AFTD.Kb.Tcs.LuPrimeFibreGcdCount
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuGcdHeight
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount

/-!
# lu_girth_of_cofactor_gcd

Topic: graphs   Node: a60ce809c3cf

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Application of the exact two-gcd formula allowing just one sign in even length and a fixed cofactor of any degree below j.

Let F be a finite field of odd order, K nonzero, k≥2, and k+4=2n or k+5=2n. Take monic D and an integer j≥2 with deg D<j and deg D+j=floor((n−1)/2). If for one cofactor root Z modulo X^(1−(n mod 2)) D the value of LUExact.tally at r=n−1 is positive, then the Lambda graph of dimension k over F has girth 2n.
-/

open Polynomial LUCount Finset Classical LUMark LUPoly LUShift LUEdge LUExact LUFlag in
theorem lu_girth_of_cofactor_gcd {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {n j k : ℕ} (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n) {K : F} (hK : K≠0)
    {D Z : F[X]} (hd : D.Monic) (m : D.natDegree+j=compressedWidth n)
    (hj : 2≤j) (hs : D.natDegree<j) (hz : Z ∈ solutions n K (X^LUCount.c n*D))
    (pos : 0<tally n j (n-1) K D Z) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨by omega⟩
  let E := FiniteField.Extension F p j
  let := Fintype.ofFinite E
  have he : Module.finrank F E=j := FiniteField.finrank_extension F p j
  have hr : n-1 ≤ 2*(D.natDegree+j)+LUCount.c n := by
    unfold compressedWidth LUCount.c at *
    omega
  have pp := pos.trans_le (single_le_sum (f:=tally n j (n-1) K D) (fun _ _ => Nat.zero_le _) hz)
  rw [←lu_prime_fibre_gcd_count h2 he hj hd.ne_zero hr] at pp
  obtain ⟨x,hx,hu⟩ : ∃ x ∈ (univ : Finset E).filter (fun x => (minpoly F x).natDegree=j),
      0 < (fibre n j (n-1) K D x).card := by
    by_contra! no
    exact pp.ne' (sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (no x hx))
  have hdeg := (mem_filter.mp hx).2
  rw [←lu_prime_prefix_fibre he hj hd.ne_zero hs hdeg] at hu
  obtain ⟨Y,u⟩ := card_pos.mp hu
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)
  have mc : D*minpoly F x ∈ mons F (compressedWidth n) := by
    exact mem_mons.mpr ⟨hd.mul hm,by rw [natDegree_mul hd.ne_zero hm.ne_zero,hdeg,m]⟩
  have hn : 3≤n := by omega
  obtain ⟨st,t,b⟩ := cut_pack hn mc u
  have free : Free (pack n (D*minpoly F x,Y)).1 (pack n (D*minpoly F x,Y)).2 (n-1) := by
    intro i j ij
    exact t.2 i j (ij.trans b.symm) (by omega)
  obtain ⟨w,⟨hw,h0,d,hz,ht⟩,_⟩ := of_free h2 hK hn st b free (one_ne_zero : (1:F)≠0)
  rw [←hw] at ht hkn ⊢
  exact lu_trace_girth w d hz h0 (by rw [ht];exact dvd_mul_left _ _) k hk hkn
