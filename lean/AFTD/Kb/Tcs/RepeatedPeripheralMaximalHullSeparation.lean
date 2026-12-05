import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# repeated_peripheral_maximal_hull_separation

Topic: graphs   Node: 624a32867c1b

Provenance: helper lemma. Residue argument for maximal early hull bins in the nearest-terminal route to arXiv:2612.02091v1, Conjecture 4.4. The underlying planted branch polynomials are described in arXiv:2302.08394.

When the positive-degree maximal early hull equations assert that a weighted product of linear factors is constant, one repeated nonzero peripheral response ratio forces that constant to vanish. After grouping distinct nonzero ratios the unmarked term and every response coefficient vanish, over any field.
-/

open Finset Polynomial

namespace MaximalHullFactor

noncomputable def linear {K : Type*} [Field K] (e : K) : K[X] := 1 + C e * X

private theorem eval_linear {K : Type*} [Field K] (x e : K) :
    (linear e).eval x = 1 + e*x := by simp [linear]

private theorem at_other {K : Type*} [Field K] (e f : K) (he : e ≠ 0) (h : e ≠ f) :
    (linear f).eval (-e⁻¹) ≠ 0 := by
  rw [eval_linear]
  intro ha
  apply h
  field_simp [he] at ha
  linear_combination ha

private theorem at_self {K : Type*} [Field K] (e : K) (he : e ≠ 0) :
    (linear e).eval (-e⁻¹) = 0 := by simp [eval_linear,he]

noncomputable def numerator {K I : Type*} [Field K] [DecidableEq I]
    (S : Finset I) (e w : I → K) (n : K) : K[X] :=
    C n * ∏ j ∈ S, linear (e j) +
    ∑ i ∈ S, C (w i) * ∏ j ∈ S.erase i, linear (e j)

private theorem value_at_pole {K I : Type*} [Field K] [DecidableEq I]
    (S : Finset I) (e w : I → K) (n : K) {i : I} (hi : i ∈ S) (he : e i ≠ 0) :
    (numerator S e w n).eval (-(e i)⁻¹) =
      w i * ∏ j ∈ S.erase i, (linear (e j)).eval (-(e i)⁻¹) := by
  classical
  simp only [numerator, eval_add, eval_mul, eval_C, eval_prod, eval_finsetSum]
  have hz : ∏ j ∈ S, (linear (e j)).eval (-(e i)⁻¹) = 0 :=
    prod_eq_zero hi (at_self _ he)
  rw [hz, mul_zero, zero_add]
  apply sum_eq_single i
  · intro j hj ne
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,hi⟩) (at_self _ he), mul_zero]
  · exact fun h => (h hi).elim

end MaximalHullFactor

open Finset Polynomial MaximalHullFactor in
theorem repeated_peripheral_maximal_hull_separation {K I : Type*} [Field K] [DecidableEq I]
    (S : Finset I) (e w : I → K) (mult : I → ℕ) (n c : K)
    (hnz : ∀ i ∈ S, e i ≠ 0) (hdist : Set.InjOn e S)
    (hr : ∃ i ∈ S, 2 ≤ mult i)
    (hid : (∏ i ∈ S, linear (e i) ^ (mult i - 1)) * numerator S e w n = C c) :
    c = 0 ∧ n = 0 ∧ ∀ i ∈ S, w i = 0 := by
  classical
  obtain ⟨j,hj,hm⟩ := hr
  have hc := congrArg (fun f : K[X] => f.eval (-(e j)⁻¹)) hid
  simp only [eval_mul, eval_prod, eval_pow, eval_C] at hc
  have hzero : ((linear (e j)).eval (-(e j)⁻¹)) ^ (mult j-1) = 0 := by
    rw [at_self _ (hnz _ hj), zero_pow (by omega)]
  rw [prod_eq_zero hj hzero,zero_mul] at hc
  have hS : (∏ i ∈ S, linear (e i) ^ (mult i - 1)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    apply pow_ne_zero
    intro h
    have hh := congrArg (fun f : K[X] => f.eval 0) h
    simpa [eval_linear] using hh
  have hnum : numerator S e w n = 0 := by
    rw [← hc, C_0] at hid
    exact (mul_eq_zero.mp hid).resolve_left hS
  have hw (i) (hi : i ∈ S) : w i = 0 := by
    have hh := value_at_pole S e w n hi (hnz _ hi)
    rw [hnum,eval_zero] at hh
    apply (mul_eq_zero.mp hh.symm).resolve_right
    apply prod_ne_zero_iff.mpr
    intro k hk
    have hk' := mem_erase.mp hk
    exact at_other _ _ (hnz _ hi) (fun heq => hk'.1 (hdist hk'.2 hi heq.symm))
  have hh := congrArg (fun f : K[X] => f.eval 0) hnum
  have hn : n = 0 := by
    simpa only [sum_eq_zero hw,add_zero] using
      (show n + ∑ i ∈ S, w i = 0 by
        simpa only [numerator,eval_add,eval_mul,eval_C,eval_prod,eval_finsetSum,eval_zero,
          eval_linear,mul_zero,add_zero,prod_const_one,mul_one,sum_eq_zero hw,add_zero] using hh)
  exact ⟨hc.symm,hn,hw⟩
