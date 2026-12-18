import AFTD.Prelude
import AFTD.Kb.Tcs.LuDyadicCharacteristicGirth
import AFTD.Kb.Tcs.LuTwoScaleGirthLimit
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph

/-!
# lu_odd_characteristic_girth_limit

Topic: graphs   Node: 217e6b045273

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2209.01896 Theorem 2 and (36) for dyadic lifting. Use LUGap.smooth from lu_two_scale_girth_limit on 2 and p.

For every field of odd positive characteristic, including the fields of orders three and five, the girth of the Lambda graph divided by k tends to one as k tends to infinity.
-/

open Filter in
theorem lu_odd_characteristic_girth_limit (F : Type) [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p≠2) :
    Tendsto (fun k : ℕ => ((lazebnik_ustimenko_lambda_graph F k).girth:ℝ)/k)
      atTop (nhds 1) := by
  have pp : Nat.Prime p := Fact.out
  have pos := pp.pos
  have hi : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  have no : ¬ p ∣ 2 := by
    intro h
    exact hp ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left pp.ne_one)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := Real.sqrt (1+ε/2)
  have sqc : c^2 = 1+ε/2 := Real.sq_sqrt (by linarith)
  have cg : 1 < c := by nlinarith [show 0 ≤ c from Real.sqrt_nonneg _]
  have cp : 0 < c := by linarith
  obtain ⟨M,mesh⟩ := LUGap.smooth pp (by decide : 1<2) no (Real.log_pos cg)
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (c/(c-1)) hi
  have loss : c < (p:ℝ)^s * (c-1) := (div_lt_iff₀ (by linarith : 0<c-1)).mp hs
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*Real.exp M*p^s/c) (8*c^2/ε))
  refine ⟨N+2,fun k hk => ?_⟩
  have kp : (0:ℝ)< k := by exact_mod_cast (by omega : 0< k)
  have top : max (2*Real.exp M*p^s/c) (8*c^2/ε)< k :=
    hN.trans_le (by exact_mod_cast (by omega : N≤k))
  have lo := (div_lt_iff₀ cp).mp (max_lt_iff.mp top).1
  have bound := (div_lt_iff₀ hε).mp (max_lt_iff.mp top).2
  let x := ((k:ℝ)+4)/2
  have hx : 0<x := by unfold x;positivity
  have hpw : 0 < (p:ℝ)^s := by positivity
  have y : 0 < c*x/p^s := by positivity
  have start : M ≤ Real.log (c*x/p^s) := by
    rw [Real.le_log_iff_exp_le y,le_div_iff₀ hpw]
    unfold x; nlinarith
  obtain ⟨i,j,u,v⟩ := mesh _ start
  have hpj : 0 < (p:ℝ)^j := by positivity
  have bpos : 0 < (2:ℝ)^i * p^j := by positivity
  have low := (div_le_iff₀ hpw).mp ((Real.log_le_log_iff y bpos).mp u)
  rw [← Real.log_mul y.ne' cp.ne'] at v
  have up := (Real.log_lt_log_iff bpos (mul_pos y cp)).mp v
  have upper := mul_lt_mul_of_pos_right up hpw
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hpw.ne'] at upper
  have jj : (1:ℝ) ≤ (p:ℝ)^j := one_le_pow₀ hi.le
  have ok : c ≤ ((p:ℝ)^j*p^s)*(c-1) := by
    apply loss.le.trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hpw.le jj) (by linarith)
  have ample : k+4 ≤ 2*(2^i*(p^(j+s)-1)+1) := by
    have l : 1 ≤ p^(j+s) := Nat.one_le_pow _ _ pos
    have v' : c*x ≤ c*((2:ℝ)^i*(p^(j+s)-1)) := by
      rw [pow_add]
      nlinarith [mul_le_mul_of_nonneg_left ok (show (0:ℝ) ≤ 2^i by positivity)]
    have kx := (mul_le_mul_iff_right₀ cp).mp v'
    have z : (k:ℝ)+4 ≤ 2*(2^i*((p:ℝ)^(j+s)-1)+1) := by unfold x at kx; linarith
    apply (Nat.cast_le (α:=ℝ)).mp
    simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub l, Nat.cast_one] using z
  obtain ⟨h₁,h₂⟩ := lu_dyadic_characteristic_girth F p i (j+s) k (by omega) ample
  let g := (lazebnik_ustimenko_lambda_graph F k).girth
  have a : (k:ℝ)+4 ≤ g := by exact_mod_cast h₁
  have z : (g:ℝ)≤2*(2^i*(p:ℝ)^(j+s)) := by exact_mod_cast h₂
  rw [Real.dist_eq]
  change |(g:ℝ)/k-1|<ε
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ kp).mpr (by linarith))),
    sub_lt_iff_lt_add,div_lt_iff₀ kp]
  rw [pow_add] at z
  unfold x at upper
  nlinarith [congrArg (fun r : ℝ => r*k) sqc]
