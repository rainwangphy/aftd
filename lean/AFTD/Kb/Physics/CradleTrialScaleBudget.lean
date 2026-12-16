import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonanceCutoffBudget

/-!
# cradle_trial_scale_budget

Topic: classical_mechanics   Node: 9ac0053c2f6a

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Square M^128 J and compare 2^(1024k+l) with 2^L using k≤(L−l)/1024. Use 1≤M≤M^128, K≤3M and J≥1. The inequality 10^30 A M^128 J ≤ n bounds both 1/n and t by 2/(10^30 A M^127). Reduce high powers by monotonicity.

For 1≤n, 1≤A, n/2≤S≤2n, J>0 with J²=2^l and (10³⁰A)² 2^L≤n², suppose 1024k≤l≤L and 1024k≤L−l. At M=2^(4k), K=2M+1 and t=MJ/S one has M^128≤J, 10³⁰ A M^128 J≤n, t≤10⁻¹¹, 10¹²M²(1/n+t)≤1/A, and A(10⁹(1/n+t)+8t²K²)≤1/K.
-/

open Finset

theorem cradle_trial_scale_budget {l L k : ℕ} {n A S J : ℝ}
    (pn : 1 ≤ n) (pa : 1 ≤ A) (ps : n/2 ≤ S) (hs : S ≤ 2*n)
    (lo : 1024*k ≤ l) (hi : 1024*k ≤ L-l) (hl : l ≤ L)
    (cap : (10^30*A)^2*2^L ≤ n^2)
    (pj : 0 < J) (eq : J^2=2^l) :
    let M := (2:ℝ)^(4*k)
    let K := 2*M+1
    let t := M*(J/S)
    M^128 ≤ J ∧ 10^30*A*M^128*J ≤ n ∧ t ≤ 1/10^11 ∧
      10^12*M^2*(1/n+t) ≤ 1/A ∧
      A*(10^9*(1/n+t)+8*t^2*K^2) ≤ 1/K := by
  intro M K t
  have m1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have mp : 0 < M := by linarith
  have sp : 0 < S := by linarith
  have np : 0 < n := by linarith
  have ap : 0 < A := by linarith
  have kp : 0 < K := by unfold K;positivity
  have tp : 0 < t := by unfold t;positivity
  have bound : M^128 ≤ J := by
    apply le_of_sq_le_sq _ pj.le
    rw [eq]
    unfold M;rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have j1 : 1 ≤ J := (one_le_pow₀ m1).trans bound
  have hi' : 10^30*A*M^128*J ≤ n := by
    apply le_of_sq_le_sq _ np.le
    rw [mul_pow,mul_pow (10^30*A),eq]
    refine le_trans ?_ cap
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold M
    rw [←pow_mul,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have t4 : 10^28*A*M^4*t ≤ 1 := by
    unfold t
    rw [←mul_assoc,←mul_div_assoc,div_le_iff₀ sp]
    have h : M^5 ≤ M^128 := pow_le_pow_right₀ m1 (by decide)
    linarith only [hi',ps,mul_le_mul_of_nonneg_left h (show 0 ≤ A*J by positivity),pn]
  have mul : 1 ≤ A*M^4 := one_le_mul_of_one_le_of_one_le pa (one_le_pow₀ m1)
  have st : t ≤ 1/10^11 := by
    linarith only [t4,mul_le_mul_of_nonneg_right mul tp.le]
  have dt : 1/n ≤ 2*t := by
    unfold t
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ np sp]
    linarith only [hs,mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le m1 j1) np.le]
  have m2 : M^2 ≤ M^4 := pow_le_pow_right₀ m1 (by decide)
  refine ⟨bound,hi',st,?_,?_⟩
  · rw [le_div_iff₀ ap]
    linarith only [t4,mul_le_mul_of_nonneg_left dt (show 0 ≤ A*M^2 by positivity),
      mul_le_mul_of_nonneg_left m2 (show 0 ≤ A*t by positivity)]
  have kt : K ≤ 3*M := by unfold K; linarith
  have m3 : M^3 ≤ M^4 := pow_le_pow_right₀ m1 (by decide)
  have kc : K^3 ≤ 27*M^4 := by
    linarith only [pow_le_pow_left₀ kp.le kt 3,m3]
  have km : K ≤ 3*M^4 := kt.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ m1 (by norm_num)) (by norm_num))
  have tk : K^3*t ≤ 27*M^4 := by
    exact (mul_le_of_le_one_right (by positivity) (by linarith : t ≤ 1)).trans kc
  rw [le_div_iff₀ kp]
  linarith only [t4,mul_le_mul_of_nonneg_left dt (show 0 ≤ A*K by positivity),
    mul_le_mul_of_nonneg_left km (show 0 ≤ A*t by positivity),
    mul_le_mul_of_nonneg_left tk (show 0 ≤ A*t by positivity)]
