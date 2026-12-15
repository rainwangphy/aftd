import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftedTraceNormIncidence
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.Op861FourierIndicatorNormIdentity
import AFTD.Kb.Tcs.G

/-!
# lu_norm_weighted_quadratic_phase

Topic: graphs   Node: ac1daaadd192

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. An elementary estimate for the second paired test at a linear cofactor. Classical character sums, compare prescribed coefficients https://arxiv.org/abs/2109.02000.

For an odd finite extension field E of order Q over F of order q let χ be any nontrivial complex additive character of E. Let a be nonzero and b arbitrary in E, and W any complex function on F bounded in modulus by one. Then the squared norm of the sum over x of W(Norm(x)) χ(ax²+bx) is at most 6q Q sqrt Q.
-/

namespace LUPhase
open Finset Classical
open scoped ComplexConjugate
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
  {a b x y : E} {χ : AddChar E ℂ}

lemma expand (U : E → ℂ) :
    ((‖∑ x, U x‖^2 : ℝ) : ℂ) = ∑ y, ∑ x, U x * conj (U y) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm,map_sum,
    Finset.mul_sum]
  simp only [Finset.sum_mul]

lemma gauss (h2 : (2:E)≠0) (hp : χ≠1) (ha : a≠0) (b : E) :
    ‖∑ x : E, χ (a*x^2+b*x)‖^2 = (Fintype.card E:ℝ) := by
  apply Complex.ofReal_injective
  rw [expand,Complex.ofReal_natCast]
  have k (y : E) :
      (∑ x, χ (a*x^2+b*x) * conj (χ (a*y^2+b*y))) =
      ∑ d, χ (a*d^2+b*d)*χ (y*(2*a*d)) := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun d => ?_)
    rw [show Equiv.addRight y d=d+y from rfl,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,
        ←AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [sum_congr rfl (fun y _ => k y),sum_comm]
  simp only [←Finset.mul_sum,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hp)]
  simp [h2,ha]

def S (χ : AddChar E ℂ) (W : F → ℂ) (a b u : E) :=
  ∑ x : E, W (Algebra.norm F x)*χ (a*(u*x)^2+b*(u*x))

lemma moment (χ : AddChar E ℂ) (W : F → ℂ) (a b : E) :
    ((∑ u, ‖S χ W a b u‖^2 : ℝ):ℂ) =
      ∑ y : E, ∑ x : E, W (Algebra.norm F x)*conj (W (Algebra.norm F y)) *
        ∑ u : E, χ ((a*(x^2-y^2))*u^2+(b*(x-y))*u) := by
  simp only [Complex.ofReal_sum,S,expand,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [map_mul,←AddChar.map_neg_eq_conj]
  rw [show a*(x^2-y^2)*u^2+b*(x-y)*u=(a*(u*x)^2+b*(u*x)) + -(a*(u*y)^2+b*(u*y)) by ring,
      AddChar.map_add_eq_mul χ (a*(u*x)^2+b*(u*x)) (-(a*(u*y)^2+b*(u*y)))]
  ring

lemma average (h2 : (2:E)≠0) (hp : χ≠1) (ha : a≠0) (b : E)
    {W : F → ℂ} (hw : ∀ t, ‖W t‖≤1) :
    ∑ u, ‖S χ W a b u‖^2 ≤ 3*(Fintype.card E:ℝ)^2*Real.sqrt (Fintype.card E) := by
  let Q := (Fintype.card E:ℝ)
  let K (x y : E) := ∑ u : E, χ ((a*(x^2-y^2))*u^2+(b*(x-y))*u)
  let A (x y : E) := W (Algebra.norm F x)*conj (W (Algebra.norm F y))*K x y
  have q : 1 ≤ Q := by unfold Q;exact_mod_cast (Fintype.card_pos (α:=E))
  have p : 0<Q := by linarith
  have h (x y : E) : ‖A x y‖ ≤ Real.sqrt Q + if x^2=y^2 then Q else 0 := by
    have l : ‖A x y‖ ≤ ‖K x y‖ := by
      unfold A
      rw [norm_mul,norm_mul,Complex.norm_conj]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul (hw (Algebra.norm F x)) (hw (Algebra.norm F y)) (norm_nonneg _) zero_le_one)
        (norm_nonneg (K x y))
    apply l.trans
    split
    · refine le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg Q))
      unfold K
      exact (norm_sum_le ..).trans (by simp [Q])
    · rename_i u
      rw [add_zero]
      have eq := gauss h2 hp (mul_ne_zero ha (sub_ne_zero.mpr u)) (b*(x-y))
      change ‖K x y‖^2=Q at eq
      exact le_of_eq (by rw [←eq,Real.sqrt_sq (norm_nonneg _)])
  have row (y : E) : ‖∑ x, A x y‖ ≤ 3*Q*Real.sqrt Q := by
    refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => h x y)).trans ?_)
    rw [sum_add_distrib,←sum_filter,sum_const,card_univ,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    have m : ((univ.filter fun x : E => x^2=y^2).card:ℝ) ≤ 2 := by
      exact_mod_cast LUCount.poly_bound (s:=univ.filter fun x : E => x^2=y^2)
        2 (by decide) (y^2) (fun x h => (mem_filter.mp h).2)
    have v : 1 ≤ Real.sqrt Q := by simpa using Real.sqrt_le_sqrt q
    change Q*Real.sqrt Q + _ ≤ _
    nlinarith
  have ne : 0≤∑ u, ‖S χ W a b u‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have eq : ∑ u, ‖S χ W a b u‖^2=‖∑ y, ∑ x, A x y‖ := by
    rw [←show ((∑ u, ‖S χ W a b u‖^2 : ℝ):ℂ) = ∑ y, ∑ x, A x y from moment χ W a b,
      Complex.norm_real,Real.norm_of_nonneg ne]
  rw [eq]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun y _ => row y)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold Q
  exact le_of_eq (by ring)

lemma stable (χ : AddChar E ℂ) (W : F → ℂ) (a b : E) (h : x≠0) :
    S χ W a b (x^(Fintype.card F-1))=S χ W a b 1 := by
  have hn : Algebra.norm F (x^(Fintype.card F-1)) = 1 := by
    rw [map_pow]
    exact FiniteField.pow_card_sub_one_eq_one _ ((Algebra.norm_ne_zero_iff (R:=F)).mpr h)
  unfold S
  refine Fintype.sum_equiv (Equiv.mulLeft₀ _ (pow_ne_zero (Fintype.card F-1) h)) _ _ fun y => ?_
  rw [one_mul,Equiv.mulLeft₀_apply,map_mul,hn,one_mul]

lemma bound (χ : AddChar E ℂ) (W : F → ℂ) (a b : E) :
    ((Fintype.card E:ℝ)-1)*‖S χ W a b 1‖^2 ≤
    (Fintype.card F:ℝ)*∑ u : E, ‖S χ W a b u‖^2 := by
  let f (u : E) := ‖S χ W a b u‖^2
  have h : ∑ x : E, f (x^(Fintype.card F-1)) ≤ (Fintype.card F:ℝ)*∑ u : E, f u := by
    have h (x : E) : f (x^(Fintype.card F-1)) = ∑ u : E, if x^(Fintype.card F-1)=u then f u else 0 := by simp
    conv_lhs => arg 2; ext x; rw [h x]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast LUAffine.incoming F u) (sq_nonneg _)
  have u : ∑ x ∈ univ.erase (0:E), f (x^(Fintype.card F-1)) = ((Fintype.card E:ℝ)-1)*f 1 := by
    rw [sum_congr rfl (g:=fun _ => f 1) (fun x hx => by
      simp only [f,stable χ W a b (mem_erase.mp hx).1]),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [←show f 1=‖S χ W a b 1‖^2 from rfl,←u]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans h

end
end LUPhase

open LUPhase in
theorem lu_norm_weighted_quadratic_phase {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (h2 : (2:E)≠0) {χ : AddChar E ℂ} (hp : χ≠1) {a : E} (ha : a≠0)
    (b : E) {W : F → ℂ} (hw : ∀ t, ‖W t‖≤1) :
    ‖∑ x : E, W (Algebra.norm F x)*χ (a*x^2+b*x)‖^2 ≤
      6*(Fintype.card F:ℝ)*Fintype.card E*Real.sqrt (Fintype.card E) := by
  let Q := (Fintype.card E:ℝ)
  have q : 2 ≤ Q := by unfold Q;exact_mod_cast (show 2≤Fintype.card E from Fintype.one_lt_card)
  have u := (bound χ W a b).trans (mul_le_mul_of_nonneg_left
    (average h2 hp ha b hw) (by positivity))
  have s : S χ W a b 1 = ∑ x : E, W (Algebra.norm F x)*χ (a*x^2+b*x) := by simp [S]
  rw [←s]
  apply le_of_mul_le_mul_left _ (show 0<Q by linarith)
  have h := mul_le_mul_of_nonneg_right (show Q≤2*(Q-1) by linarith) (sq_nonneg ‖S χ W a b 1‖)
  unfold Q at *
  linarith only [u,h]
