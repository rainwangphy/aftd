import AFTD.Prelude
import AFTD.Kb.Tcs.LuPowerSplitSixteen
import AFTD.Kb.Tcs.LuUniformGirthBound
import AFTD.Kb.Tcs.LuGirthTwoThirds
import AFTD.Kb.Tcs.LuMonomialInflation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuPowerSplitPair
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# lu_uniform_girth_sqrt

Topic: graphs   Node: f374ebe7a728

Provenance: original. Related work: OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2209.01896, Theorem 2 and (36), lu_uniform_girth_bound, and the sparse simultaneous power splits in lu_power_split_sixteen. Sparse chain certificates from experiments 66134–57 and 66173, using lu_sparse_power.

For every finite field of odd order at least five and every k at least two, if R is a natural number with k+4≤R², then the girth of the Lambda graph is between k+4 and k+4+241R.
-/

theorem lu_uniform_girth_sqrt (F : Type) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (k R : ℕ) (hk : 2 ≤ k) (hx : k+4 ≤ R^2)
    (hq : 5 ≤ Fintype.card F) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4+241*R := by
  classical
  have h2 : (2:F) ≠ 0 := LUInflate.odd_char (p:=p) hp
  have hr : 2 ≤ R := by
    by_contra! r
    have h := Nat.pow_le_pow_left (show R≤1 by omega) 2
    rw [one_pow] at h;omega
  obtain ⟨P,l,h,g⟩ := LUUniform.start F p hp hr
  let a := (k+3)/(8*(P-1))
  have z : a*(8*(P-1)) ≤ k+3 := Nat.div_mul_le_self _ _
  have small : 8*a ≤ R := by
    apply (mul_le_mul_iff_left₀ (by omega : 0<R)).mp
    nlinarith [Nat.mul_le_mul_left a (show R ≤ P-1 by omega)]
  have e : LUInflate.Path F a := by
    obtain ⟨A,g,_⟩ := lu_sparse_split_all F hq h2 (a+1) (Nat.succ_pos _)
    exact LUInflate.path_good h2 g
  have v : LUInflate.Path F 0 := ⟨[1],1,rfl,by simp,one_ne_zero,by simp [lu_transfer]⟩
  have low : k+4 ≤ 8*(P-1)*(a+1)*(0+1) := by
    rw [zero_add,mul_one]
    exact Nat.lt_mul_div_succ (k+3) (by omega)
  obtain ⟨below,above⟩ := LUUniform.path_bound F hk (by omega) g e v low
  refine ⟨below,above.trans ?_⟩
  have m : 8*P*(a+1)=a*(8*(P-1))+8*a+8*P := by
    nth_rw 1 3 [←Nat.sub_add_cancel (by omega : 1≤P)];ring
  rw [zero_add,mul_one,m]
  omega
