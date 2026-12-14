import AFTD.Prelude
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.C

/-!
# lu_girth_of_uncovered_modulus

Topic: graphs   Node: 27b139b77384

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Short polynomial norm sieve for the determinant remainder criterion. The modulus need not be irreducible.

For an odd finite field F, k≥2, k+4=2n or k+5=2n, and K≠0, write e=n mod 2, h=floor(n/2), c=1−e, m=h−c. Take a monic D of degree m for which solutions n K (X^c D) is nonempty. Put U(f,g)=X^e f(X^h g−f)−Kg². If D divides no such U with f,g nonzero and either deg f+deg g≤m−2 or deg f+deg g≤h−2 and X dividing U, then the Lambda graph over F of dimension k has girth 2n. A negative upper bound on the degree sum permits no pairs.
-/

namespace LUNorm
open Polynomial Finset Classical LUCount LUCurve LUShift LUMark LUPoly LUGap
variable {F : Type} [Field F] {n k a b : ℕ} {K : F} {f g Y D R : F[X]}
noncomputable section

def form (n : ℕ) (K : F) (f g : F[X]) :=
  X^(n%2)*f*(X^(n/2)*g-f)-C K*g^2

def short (n : ℕ) (K : F) (f g : F[X]) : Prop :=
  f≠0 ∧ g≠0 ∧ (f.natDegree+g.natDegree+2 ≤ compressedWidth n ∨
    (f.natDegree+g.natDegree+2 ≤ n/2 ∧ X ∣ form n K f g))

lemma first (h : R ∣ H n K Y) (t : R ∣ f-Y*g) : R ∣ form n K f g := by
  have u := dvd_add (dvd_mul_of_dvd_right h (g^2))
    (dvd_mul_of_dvd_right t (X^(n%2)*(X^(n/2)*g-f-Y*g)))
  convert u using 1
  unfold H form
  ring

lemma second (h : D ∣ H n K Y) (t : D ∣ f-X^(n%2)*Y*g) :
    D ∣ form n K (C K*g) f := by
  have u := dvd_add (dvd_mul_of_dvd_right h (C K*X^(n%2)*g^2))
    (dvd_mul_of_dvd_right t (C K*(X^(n%2)*X^(n/2)*g-f-X^(n%2)*Y*g)))
  convert u using 1
  unfold H form
  ring

lemma zero_pair {A B : F[X]} (hr : R≠0) (hp : R ∣ A*B-C K) (hk : K≠0)
    (hab : a+b=R.natDegree) (hf : Low f a) (hg : Low g b) (rel : R ∣ f-A*g)
    (z : f=0 ∨ g=0) : f=0 ∧ g=0 := by
  have lo {P : F[X]} (hp : Low P R.natDegree) (t : R ∣ P) : P=0 :=
    LUHeads.from_low hp (degree_eq_natDegree hr) t
  rcases z with z|z
  · subst f
    rw [zero_sub,dvd_neg] at rel
    have d : R ∣ C K*g := by
      have u := dvd_sub (dvd_mul_of_dvd_left rel B) (dvd_mul_of_dvd_left hp g)
      convert u using 1
      ring
    have v := dvd_mul_of_dvd_left d (C K⁻¹)
    rw [mul_right_comm,←map_mul,mul_inv_cancel₀ hk,map_one,one_mul] at v
    exact ⟨rfl,lo (hg.mono (by omega)) v⟩
  · subst g
    rw [mul_zero,sub_zero] at rel
    exact ⟨lo (hf.mono (by omega)) rel,rfl⟩

lemma clears (hk : K≠0) (hm : D.Monic) (m : D.natDegree=compressedWidth n)
    (h : X^LUCount.c n*D ∣ H n K Y)
    (s : ∀ f g : F[X], short n K f g → ¬ D ∣ form n K f g) :
    splitTest (subst2 (LUCount.c n) D) (subst2 (n%2) Y) (n-1) := by
  have he : n%2+LUCount.c n=1 := by unfold LUCount.c; omega
  have hc : LUCount.c n=1-n%2 := rfl
  unfold compressedWidth at m
  rw [lu_parity_split_iff he hm.ne_zero]
  have e : (X^LUCount.c n*D).natDegree=LUCount.c n+D.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hm.ne_zero,natDegree_X_pow]
  constructor
  · refine ⟨by omega,?_⟩
    intro a b ha _ f g hf hg hv
    by_cases u : f=0 ∨ g=0
    · have u' : X^LUCount.c n*D ∣ Y*(X^(n%2)*(X^(n/2)-Y))-C K := by
        unfold H at h
        rwa [←mul_assoc,mul_comm Y]
      exact zero_pair ((monic_X_pow _).mul hm).ne_zero u' hk ha hf hg hv u
    obtain ⟨nf,ng⟩ := not_or.mp u
    have df := hf.deg nf
    have dg := hg.deg ng
    have z := first h hv
    have sh : short n K f g := by
      refine ⟨nf,ng,?_⟩
      unfold compressedWidth
      by_cases v : LUCount.c n=0
      · left;omega
      right
      refine ⟨by omega,?_⟩
      rw [show LUCount.c n=1 by omega,pow_one] at z
      exact (dvd_mul_right ..).trans z
    exact (s f g sh ((dvd_mul_left ..).trans z)).elim
  · refine ⟨by omega,?_⟩
    intro a b ha _ f g hf hg hv
    have hr := (dvd_mul_left D ((X:F[X])^LUCount.c n)).trans h
    by_cases u : f=0 ∨ g=0
    · exact zero_pair hm.ne_zero (B:=X^(n/2)-Y) hr hk ha hf hg hv u
    obtain ⟨nf,ng⟩ := not_or.mp u
    have df := hf.deg nf
    have dg := hg.deg ng
    have sh : short n K (C K*g) f := by
      refine ⟨mul_ne_zero (C_ne_zero.mpr hk) ng,nf,.inl ?_⟩
      rw [natDegree_C_mul hk]
      unfold compressedWidth
      omega
    exact (s _ _ sh (second hr hv)).elim

end
end LUNorm

open Polynomial LUCount Finset Classical LUMark LUPoly LUNorm LUShift LUEdge in
theorem lu_girth_of_uncovered_modulus {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n) {K : F} (hK : K≠0)
    {D : F[X]} (hd : D.Monic) (m : D.natDegree=compressedWidth n)
    (hy : (solutions n K (X^(LUCount.c n)*D)).Nonempty)
    (s : ∀ f g : F[X], short n K f g → ¬ D ∣ form n K f g) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
  obtain ⟨Y,hY⟩ := hy
  have hn : 3 ≤ n := by omega
  have u : Y ∈ cutRoots n K (n-1) D := mem_filter.mpr ⟨hY,
    LUNorm.clears hK hd m ((mem_sol ((monic_X_pow _).mul hd).ne_zero).mp hY).2 s⟩
  obtain ⟨st,t,b⟩ := cut_pack hn (mem_mons.mpr ⟨hd,m⟩) u
  have free : Free (pack n (D,Y)).1 (pack n (D,Y)).2 (n-1) := by
    intro i j ij
    exact t.2 i j (ij.trans b.symm) (by omega)
  obtain ⟨w,⟨hw,h0,d,hz,ht⟩,_⟩ := of_free h2 hK hn st b free (one_ne_zero : (1:F)≠0)
  rw [←hw] at ht hkn ⊢
  exact lu_trace_girth w d hz h0 (by rw [ht];exact dvd_mul_left _ _) k hk hkn
