import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_parity_stability

Topic: classical_mechanics   Node: 94afc4da294e

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. This is a finite stability bound for a step in the arbitrary-length construction, complementary to the first-gap instability. Related perturbation estimates in doi:10.1137/S0895479802410098 and doi:10.1016/j.laa.2004.08.031 concern tridiagonal recurrence coefficients. Here the bound concerns the actual maximum ratios of masses and springs, conditional on common parity data. It does not supply the required rounding or eliminate the logarithmic length factor.

Let n≥1 and L be natural numbers. Let x,y be strictly increasing lists of n+1 real squared frequencies with x₀=y₀=0. Let m,M be mass lists of length n+1 and k,K spring lists of length n, all invariant under reversal. Assume spectral data V of type CradleCuts.Spectral x m k and W of type CradleCuts.Spectral y M K, so each list of squared frequencies and endpoint weights belongs to the indicated chain. Suppose 0<t≤1, t≤V.p 0 times mᵢ and xᵢ≤t·2^L for every i, with 1≤xᵢ for i>0. Let e,c,s be real with 0≤e≤1/100, c>0, c (W.p 0 · CradleWave.P y) = V.p 0 · CradleWave.P x, and s²=1. Here CradleWave.P is the product over strictly positive indices. For every j with (−1)^j=s assume xⱼ=yⱼ and 2|c W.p j − V.p j| ≤ e V.p j. If the contrast of (m,k) is at most R≥0, the contrast of (M,K) is at most (1+40e)^(6(2(L+1)+1)) R.
-/

namespace CradleScale
open Finset Polynomial
open CradleCuts hiding P
noncomputable section
variable {n : ℕ} {x y m M : Vec n} {k K : Fin n → ℝ}

theorem top (V : Spectral x m k) (h0 : x 0 = 0) (hx : StrictMono x)
    (hn : 0 < n) (f : ℝ[X]) (d : f.natDegree ≤ n) :
    (∑ j, V.p j * (-1:ℝ)^j.val * f.eval (x j)) =
      V.p 0 * CradleWave.P x * ((-1:ℝ)^n*f.coeff n) := by
  let S := (univ : Finset (Fin (n+1))).erase 0
  let g := ∏ j ∈ S, (X-C (x j))
  have dg : g.natDegree = n := by simp [g,S,card_erase_of_mem]
  have mg : g.Monic := monic_prod_X_sub_C _ _
  let t := f-C (f.coeff n)*g
  have dt : t.natDegree ≤ n := natDegree_sub_le _ _ |>.trans
    (max_le d ((natDegree_C_mul_le _ _).trans dg.le))
  have lt : t.natDegree < n := by
    by_contra! a
    have l := le_antisymm dt a
    have e : t.coeff n = 0 := by
      have z := mg.coeff_natDegree
      rw [dg] at z
      simp [t,coeff_C_mul,z]
    rw [←l,←leadingCoeff] at e
    simp [leadingCoeff_eq_zero.mp e] at l
    omega
  have eq (i) : V.v (Fin.last n) i = (-1:ℝ)^i.val := CradleWave.parity V hx i
  have a := zero_poly V (Fin.last n) t lt
  simp only [eq,t,eval_sub,eval_mul,eval_C,mul_sub,sum_sub_distrib] at a
  rw [sub_eq_zero.mp a,sum_eq_single 0]
  · have e : g.eval (x 0) = (-1:ℝ)^n * CradleWave.P x := by
      simp only [g,eval_prod,eval_sub,eval_X,eval_C,h0,zero_sub]
      rw [Finset.prod_neg]
      simp [S,card_erase_of_mem,CradleWave.P]
    rw [e,Fin.val_zero,pow_zero];ring
  · intro j _ ne
    have l : j ∈ S := by simp [S,ne]
    have w : g.eval (x j) = 0 := by
      rw [show g = _ from rfl,eval_prod]
      exact prod_eq_zero l (by simp)
    rw [w];ring
  · simp

theorem same_grid (V : Spectral x m k) (W : Spectral y M K)
    (h0 : x 0 = 0) (hx : StrictMono x) (g0 : y 0 = 0) (hy : StrictMono y)
    (hn : 0 < n) (c s e : ℝ) (pe : 0 ≤ e)
    (scale : c * (W.p 0 * CradleWave.P y) = V.p 0 * CradleWave.P x)
    (ss : s^2 = 1)
    (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = s →
      x j = y j ∧ 2*|c * W.p j - V.p j| ≤ e * V.p j) :
    ∃ z : Vec n, near e (wf V 1) z ∧ moments n x z y (wf W c) := by
  let z := fun j => V.p j + (1+s*(-1:ℝ)^j.val)*(c*W.p j - V.p j)
  have sign (j : Fin (n+1)) : (-1:ℝ)^j.val = s ∨ (-1:ℝ)^j.val = -s := by
    have a : ((-1:ℝ)^j.val)^2 = s^2 := by
      rw [ss,←pow_mul,mul_comm,pow_mul];norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp a
  refine ⟨z,?_,?_⟩
  · intro i
    rcases sign i with u|u
    · have a := (common i u).2
      unfold wf z
      rw [u,←sq,ss]
      rw [show 1*V.p i - (V.p i + (1+1)*(c*W.p i-V.p i)) =
        -(2*(c*W.p i-V.p i)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),one_mul]
      exact a
    · unfold wf z
      rw [u,mul_neg,←sq,ss];simp
      exact mul_nonneg pe (V.pp _).le
  intro f d
  have a := top V h0 hx hn f d
  have b := top W g0 hy hn f d
  have h (i) : z i * f.eval (x i) = wf W c i * f.eval (y i) +
      s*(c*(W.p i*(-1:ℝ)^i.val*f.eval (y i))-V.p i*(-1:ℝ)^i.val*f.eval (x i)) := by
    unfold z wf
    rcases sign i with r|r
    · rw [(common i r).1];ring
    · rw [r]
      linear_combination (-c*W.p i*f.eval (x i)+c*W.p i*f.eval (y i))*ss
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum,a,b,←mul_assoc c,scale,sub_self,mul_zero,add_zero]
end
end CradleScale

theorem spring_chain_parity_stability {n L : ℕ} (hn : 0 < n)
    {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {t c e s R : ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (h0 : x 0 = 0) (hx : StrictMono x) (g0 : y 0 = 0) (hy : StrictMono y)
    (mm : ∀ i, m i.rev = m i) (mm' : ∀ i, M i.rev = M i)
    (km : ∀ i, k i.rev = k i) (km' : ∀ i, K i.rev = K i)
    (floor : ∀ i, i ≠ 0 → 1 ≤ x i) (mx : ∀ i, x i ≤ t*2^L)
    (pt : 0 < t) (ut : t ≤ 1) (start : ∀ i, t ≤ V.p 0 * m i)
    (pe : 0 ≤ e) (se : e ≤ 1/100) (pc : 0 < c)
    (scale : c * (W.p 0 * CradleWave.P y) = V.p 0 * CradleWave.P x)
    (ss : s^2 = 1)
    (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = s →
      x j = y j ∧ 2*|c * W.p j - V.p j| ≤ e * V.p j)
    (pr : 0 ≤ R) (old : spring_chain_contrast m k ≤ R) :
    spring_chain_contrast M K ≤ (1+40*e)^(6*(2*(L+1)+1))*R := by
  obtain ⟨z,ne,mom⟩ := CradleScale.same_grid V W h0 hx g0 hy hn c s e pe scale ss common
  have h : CradleScale.Shift V W z c t e L :=
    ⟨h0,g0,floor,mx,pt,ut,start,pe,se,pc,ne,mom,mm,mm',km,km'⟩
  rw [Nat.mul_comm 6,pow_mul]
  exact spring_chain_moment_stability h pr old
