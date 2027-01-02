import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStrictChart

/-!
# hypermetric_stationary_diagonal_reduction

Topic: combinatorics   Node: 391649638719

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Investigation of the sign criterion for full-rank stationary configurations. The new quadratic test is not asserted in the source.

Let A be a real symmetric array on a finite set I with zero diagonal, positive off the diagonal and strictly negative quadratic form on nonzero zero-sum vectors. Let B be real on a finite set J squared with positive diagonal, X,L real on I × J, and X positive entrywise. Assume column sums of L are 1, AL=X and (XᵀL)ⱼⱼ=2Bⱼⱼ. Assume also the following diagonal test. For all i,j, the product of Lᵢⱼ with Xᵢⱼ²/Bⱼⱼ − ∑ₖ Aᵢₖ² Lₖⱼ/Xₖⱼ is nonnegative. Then L is entrywise nonnegative.
-/

open Matrix Finset
set_option maxHeartbeats 1200000

private lemma hmd_sign {I : Type*} [Fintype I]
    (D : I → I → ℝ) (p : I → ℝ)
    (pos : ∀ i k, i ≠ k → 0 < D i k) (dia : ∀ i, D i i = 0)
    (sym : ∀ i k, D i k = D k i)
    (mass : ∑ i, p i = 1) (dp : ∀ i, ∑ k, D i k * p k = 1)
    (ps : (Matrix.of fun i k => 1 - D i k).PosSemidef)
    (test : ∀ i, 0 ≤ p i * (2 - ∑ k, D i k ^ 2 * p k)) :
    ∀ i, 0 ≤ p i := by
  classical
  let G : Matrix I I ℝ := of fun i k => 1 - D i k
  let H := Matrix.hadamard G G
  have hp : H.PosSemidef := ps.hadamard ps
  have hval (i k) : H i k = (1 - D i k)^2 := by
    simp only [H, G, Matrix.hadamard_apply, of_apply, sq]
  have hs : Hᵀ = H := by
    ext i k
    rw [transpose_apply,hval,hval,sym]
  let m := H *ᵥ p
  have tt (i) : 0 ≤ p i * (1 - m i) := by
    have e : m i = (∑ k, D i k^2 * p k) - 1 := by
      calc
        _ = (∑ k, D i k ^ 2 * p k) - 2*(∑ k, D i k * p k) + ∑ k, p k := by
          rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          change H i k * p k = _
          rw [hval]
          ring
        _ = _ := by rw [dp,mass]; ring
    rw [e,show (1:ℝ) - ((∑ k, D i k^2 * p k) - 1) = 2 - ∑ k, D i k^2 * p k by ring]
    exact test i
  have total : (∑ k, p k * (1 - m k)) = 1 - p ⬝ᵥ H *ᵥ p := by
    simp only [mul_sub,mul_one, sum_sub_distrib, mass, dotProduct,m]
  have ub : p ⬝ᵥ H *ᵥ p ≤ 1 := by
    apply sub_nonneg.mp
    rw [← total]
    exact sum_nonneg fun k _ => tt k
  intro i
  by_contra! bad
  have lower : 1 ≤ m i := by
    by_contra! g
    exact (mul_neg_of_neg_of_pos bad (sub_pos.mpr g)).not_ge (tt i)
  let e : I → ℝ := Pi.single i 1
  have act (k) : (H *ᵥ e) k = H k i := by simp [e]
  have sc (z : I → ℝ) : e ⬝ᵥ z = z i := by simp [e]
  have form : (p-e) ⬝ᵥ H *ᵥ (p-e) = p ⬝ᵥ H *ᵥ p - 2 * m i + 1 := by
    have sw : p ⬝ᵥ H *ᵥ e = e ⬝ᵥ H *ᵥ p := by
      rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
    rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,sw,sc,sc,act,hval,dia]
    change _ - m i - (m i - _) = _
    ring
  have ge : 0 ≤ (p-e) ⬝ᵥ H *ᵥ (p-e) := by
    simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg (p-e)
  have null : H *ᵥ (p-e) = 0 := by
    apply (hp.dotProduct_mulVec_zero_iff (p-e)).mp
    rw [star_trivial]
    linarith only [form,ge,ub,lower]
  have ms (k) : m k = H k i := by
    rw [mulVec_sub] at null
    exact (congrFun (sub_eq_zero.mp null) k).trans (act k)
  have zt : (∑ k, p k * (1 - m k)) = 0 := by
    rw [total]; linarith only [form,ge,ub,lower]
  have zero := (sum_eq_zero_iff_of_nonneg (fun k _ => tt k)).mp zt
  have de (k) (ne : k ≠ i) : D i k * p k = 2 * p k := by
    by_cases z : p k = 0
    · simp [z]
    have t := (mul_eq_zero.mp (zero k (mem_univ _))).resolve_left z
    rw [ms,hval,sym k i] at t
    have e2 : D i k = 2 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show D i k * (D i k - 2) = 0 by linarith only [t])).resolve_left
      exact (pos _ _ ne.symm).ne'
    rw [e2]
  have last : (∑ k, D i k * p k) = 2 * (∑ k, p k) - 2 * p i := by
    have z : (∑ k, if k = i then 2 * p k else 0) = 2 * p i := by simp
    rw [mul_sum,← z,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : k=i
    · subst k; simp [dia]
    simp [e,de k e]
  linarith only [last,dp i,mass,bad]

open Finset in
theorem hypermetric_stationary_diagonal_reduction {I J : Type*} [Fintype I] [Fintype J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X L : I → J → ℝ)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j, 0 < B j j) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i)
    (neg : ∀ v : I → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
      (∑ i, ∑ k, v i * v k * A i k) < 0)
    (mass : ∀ j, ∑ i, L i j = 1)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (diag : ∀ j, ∑ i, X i j * L i j = 2 * B j j)
    (test : ∀ i j, 0 ≤ L i j * (X i j ^ 2 / B j j - ∑ k, A i k ^ 2 * L k j / X k j)) :
    ∀ i j, 0 ≤ L i j := by
  classical
  intro i j
  let r := 2 * B j j
  let x := fun k => X k j
  let p := fun k => x k * L k j / r
  let D := fun k l => r * A k l / (x k * x l)
  have xp (k) : 0 < x k := hx k j
  have rp : 0 < r := mul_pos (by norm_num) (hb j)
  have dp (k l) (ne : k ≠ l) : 0 < D k l :=
    div_pos (mul_pos rp (ha k l ne)) (mul_pos (xp _) (xp _))
  have ds (k l) : D k l = D l k := by unfold D; rw [asym k l,mul_comm (x k)]
  have dd (k) : D k k = 0 := by simp [D,aa]
  have pm : (∑ k, p k) = 1 := by
    unfold p x
    rw [← sum_div,diag]; exact div_self rp.ne'
  have center (k) : (∑ l, D k l * p l) = 1 := by
    calc
      _ = (∑ l, A k l * L l j) / x k := by
        rw [sum_div]
        refine sum_congr rfl fun l _ => ?_
        unfold D p
        field_simp [rp.ne',(xp l).ne',(xp k).ne']
      _ = _ := by rw [mix]; exact div_self (xp k).ne'
  have bd := (hypermetric_strict_chart A (fun k => L k j) x r asym neg (mass j)
    (fun k => mix k j) (diag j) xp rp).1
  have ps : (Matrix.of fun k l => 1-D k l).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
    · ext k l; simp only [conjTranspose_apply,of_apply,star_trivial,ds l k]
    have key : (∑ k, ∑ l, v k * (D k l * v l)) ≤ (∑ k, v k)^2 := by
      have h := bd (fun k => v k / x k)
      have eq : (∑ k, x k * (v k / x k)) = ∑ k, v k :=
        sum_congr rfl fun k _ => mul_div_cancel₀ _ (xp k).ne'
      rw [eq] at h
      refine le_trans (le_of_eq ?_) h
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      unfold D
      field_simp [(xp k).ne',(xp l).ne']
    simp only [star_trivial,dotProduct,mulVec,of_apply,sub_mul,one_mul,mul_sum,
      mul_sub,sum_sub_distrib]
    rw [sq,sum_mul] at key
    simp_rw [mul_sum] at key
    exact sub_nonneg.mpr key
  have t (k) : 0 ≤ p k * (2 - ∑ l, D k l ^ 2 * p l) := by
    have val : (∑ l, D k l ^ 2 * p l) =
        r / (x k)^2 * (∑ l, A k l^2 * L l j / X l j) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      unfold D p
      change _ = _ * (_ / x l)
      field_simp [(xp k).ne',(xp l).ne',rp.ne']
    rw [val]
    apply le_trans (div_nonneg (test k j) (xp k).le)
    apply le_of_eq
    unfold p
    change L k j * (x k^2 / B j j - _) / x k = _
    unfold r
    field_simp [(xp k).ne',(hb j).ne']
    <;> ring
  have hp := hmd_sign D p dp dd ds pm center ps t i
  have nn : 0 ≤ x i * L i j := by simpa only [zero_mul] using (le_div_iff₀ rp).mp hp
  exact nonneg_of_mul_nonneg_right nn (xp i)
