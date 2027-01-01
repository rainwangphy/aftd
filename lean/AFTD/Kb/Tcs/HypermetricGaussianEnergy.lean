import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricFrameBound
import AFTD.Kb.Tcs.HypermetricExponentialPsd

/-!
# hypermetric_gaussian_energy

Topic: combinatorics   Node: 1c06de4fb179

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let the negative set N and its complement have equal positive size s, with charges w equal to −1 on N and +1 elsewhere. Let q be positive on N and D have diagonal 2q there and zero elsewhere, with rᵢ+rⱼ−Dᵢⱼ positive semidefinite. At every t>0 the ordered signed sum of exp(−tD) off the diagonal plus twice the negative sum of exp(−tq) plus the negative sum of exp(−2tq) is at least the square of the negative sum of exp(−tq) divided by s.
-/

open Finset in
theorem hypermetric_gaussian_energy {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℝ) (r q w : I → ℝ) (N : Finset I)
    (hs : 0 < N.card) (hsize : Nᶜ.card = N.card)
    (hw : ∀ i, w i = if i ∈ N then -1 else 1)
    (hq : ∀ i ∈ N, 0 < q i)
    (hd : ∀ i, D i i = if i ∈ N then 2 * q i else 0)
    (h : (Matrix.of fun i j => r i + r j - D i j).PosSemidef)
    (t : ℝ) (ht : 0 < t) :
    0 ≤ (∑ i, ∑ j ∈ univ.erase i, w i * w j * Real.exp (-t * D i j)) +
      2 * (∑ j ∈ N, Real.exp (-t * q j)) + (∑ j ∈ N, Real.exp (-t * (2*q j))) -
      (∑ j ∈ N, ∑ k ∈ N, Real.exp (-t * (q j + q k))) / N.card := by
  let K : Matrix I I ℝ := Matrix.of fun i j => Real.exp (-(t/2) * D i j)
  have hk : K.PosSemidef := hypermetric_exponential_psd D r h (t/2) (by positivity)
  have ksq (i j : I) : K i j ^ 2 = Real.exp (-t * D i j) := by
    simp only [K,Matrix.of_apply,sq,← Real.exp_add]
    congr 1
    ring
  let T := ∑ j ∈ N, Real.exp (-t * q j)
  let s := (N.card : ℝ)
  have sp : 0 < s := by
    unfold s
    exact_mod_cast hs
  have tp : T ≤ s := by
    calc
      _ ≤ ∑ _j ∈ N, (1:ℝ) := sum_le_sum fun j hj =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq j hj).le)
      _ = s := by simp [s]
  have hv : ∀ i ∉ Nᶜ, w i ≤ 0 := by
    intro i hi
    simp only [mem_compl, not_not] at hi
    simp [hw,hi]
  have f := hypermetric_frame_bound K hk w Nᶜ hv ((s-T)/s)
    (div_nonneg (sub_nonneg.mpr tp) sp.le)
  have diag : (∑ i, w i * K i i) = s - T := by
    rw [← sum_compl_add_sum N]
    have a : (∑ i ∈ Nᶜ, w i * K i i) = s := by
      calc
        _ = ∑ _i ∈ Nᶜ, (1:ℝ) := sum_congr rfl fun i hi => by
          simp [hw,K,hd,mem_compl.mp hi]
        _ = s := by simp [hsize,s]
    have b : (∑ i ∈ N, w i * K i i) = -T := by
      unfold T
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp [hw,K,hd,hi]
      ring
    rw [a,b,sub_eq_add_neg]
  have diagsq : (∑ i, w i * w i * Real.exp (-t * D i i)) =
      s + ∑ j ∈ N, Real.exp (-t * (2*q j)) := by
    rw [← sum_compl_add_sum N]
    apply congrArg₂ (· + ·)
    · calc
        _ = ∑ _i ∈ Nᶜ, (1:ℝ) := sum_congr rfl fun i hi => by
          simp [hw,hd,mem_compl.mp hi]
        _ = s := by simp [hsize,s]
    · exact sum_congr rfl fun i hi => by simp [hw,hd,hi]
  have ee : (∑ i, ∑ j, w i * w j * Real.exp (-t * D i j)) =
      (∑ i, ∑ j ∈ univ.erase i, w i * w j * Real.exp (-t * D i j)) +
      (s + ∑ j ∈ N, Real.exp (-t * (2*q j))) := by
    rw [← diagsq, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_erase_add univ
      (fun j => w i * w j * Real.exp (-t * D i j)) (mem_univ i)).symm
  have corr : (∑ j ∈ N, ∑ k ∈ N, Real.exp (-t * (q j + q k))) = T^2 := by
    simp only [T,sq, sum_mul, mul_sum, mul_add,Real.exp_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [diag,hsize,ksq,ee] at f
  rw [corr]
  have aux : 2*((s-T)/s)*(s-T) - s*((s-T)/s)^2 = s - 2*T + T^2/s := by
    field_simp
    ring
  change 2*((s-T)/s)*(s-T) - s*((s-T)/s)^2 ≤ _ at f
  rw [aux] at f
  unfold s T at f
  linarith only [f]
