import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricLaplaceLog
import AFTD.Kb.Tcs.HypermetricGaussianEnergy

/-!
# hypermetric_log_offset_bound

Topic: combinatorics   Node: 97e9edf9702d

Provenance: original. Related work: OP-4383, arXiv:2612.38194, Proposition 4.3 and Theorem 1.8. The paper bounds the normalized product by (2√3)ˢ. The new estimate depends on the offsets and gives 1 for equal offsets.

Let I be a finite type with decidable equality, D a real matrix on I, r,q,w real functions on I, N a subset with s=|N|>0 and |I∖N|=s. Write wᵢ=−1 on N, +1 outside N. Suppose qᵢ>0 on N, Dᵢᵢ=2qᵢ on N and Dᵢᵢ=0 elsewhere, Dᵢⱼ>0 for i≠j, and the matrix with entries rᵢ+rⱼ−Dᵢⱼ is positive semidefinite. Then ∑ᵢ∑ⱼ≠ᵢ wᵢwⱼ log Dᵢⱼ + 2∑ⱼ∈N log qⱼ ≤ (∑ⱼ∈N∑ₖ∈N log(qⱼ+qₖ))/s − ∑ⱼ∈N log(2qⱼ). All double sums are ordered and the sum over N×N includes the diagonal.
-/

open Finset in
theorem hypermetric_log_offset_bound {I : Type*} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℝ) (r q w : I → ℝ) (N : Finset I)
    (hs : 0 < N.card) (hsize : Nᶜ.card = N.card)
    (hw : ∀ i, w i = if i ∈ N then -1 else 1)
    (hq : ∀ i ∈ N, 0 < q i)
    (hd : ∀ i, D i i = if i ∈ N then 2 * q i else 0)
    (h : (Matrix.of fun i j => r i + r j - D i j).PosSemidef)
    (hp : ∀ i j, i ≠ j → 0 < D i j) :
    (∑ i, ∑ j ∈ univ.erase i, w i * w j * Real.log (D i j)) +
      2 * (∑ j ∈ N, Real.log (q j)) ≤
      (∑ j ∈ N, ∑ k ∈ N, Real.log (q j + q k)) / N.card -
      ∑ j ∈ N, Real.log (2 * q j) := by
  let L : (ℝ → ℝ) →L[ℝ] ℝ := {
    toFun := fun g => (∑ i, ∑ j ∈ univ.erase i, w i * w j * g (D i j)) +
      2 * (∑ j ∈ N, g (q j)) + (∑ j ∈ N, g (2*q j)) -
      (∑ j ∈ N, ∑ k ∈ N, g (q j + q k)) / N.card
    map_add' := by
      intro a b
      simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]
      ring
    map_smul' := by
      intro a b
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      simp only [mul_left_comm _ a, ← mul_sum,mul_div_assoc, mul_sub, mul_add]
    cont := by fun_prop }
  let x := fun a : ℝ => if 0 < a then a else 1
  have hx : ∀ i, 0 < x i := by
    intro i
    unfold x
    split <;> linarith
  have app (g : ℝ → ℝ) : L (fun i => g (x i)) = L g := by
    dsimp [L]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by
        rw [show x (D i j) = D i j from if_pos (hp i j (mem_erase.mp hj).1.symm)]
    · exact congrArg (2 * ·) (sum_congr rfl fun j hj => by simp [x,hq j hj])
    · exact sum_congr rfl fun j hj => by simp [x,mul_pos (by norm_num : (0:ℝ)<2) (hq j hj)]
    · exact congrArg (· / (N.card:ℝ)) (sum_congr rfl fun j hj => sum_congr rfl fun k hk => by
        simp [x,add_pos (hq j hj) (hq k hk)])
  have zero : L (fun _ => 1) = 0 := by
    have sw : ∑ i, w i = 0 := by
      rw [← sum_compl_add_sum N]
      have a : ∑ i ∈ Nᶜ, w i = N.card := by
        calc
          _ = ∑ _i ∈ Nᶜ, (1:ℝ) := sum_congr rfl fun i hi => by simp [hw,mem_compl.mp hi]
          _ = N.card := by simp [hsize]
      have b : ∑ i ∈ N, w i = -(N.card:ℝ) := by
        calc
          _ = ∑ _i ∈ N, (-1:ℝ) := sum_congr rfl fun i hi => by simp [hw,hi]
          _ = -(N.card:ℝ) := by simp
      rw [a,b,add_neg_cancel]
    have row (i : I) : (∑ j ∈ univ.erase i, w i * w j * 1) = -1 := by
      have e := sum_erase_add univ (fun j => w i * w j * 1) (mem_univ i)
      have z : w i * w i = 1 := by
        rw [hw]
        split <;> norm_num
      simp only [mul_one, z] at e ⊢
      rw [← mul_sum univ w (w i), sw, mul_zero] at e
      linarith
    have count : Fintype.card I = N.card + N.card := by
      simpa only [hsize] using (card_compl_add_card N).symm
    have pos : 0 < (N.card : ℝ) := by exact_mod_cast hs
    dsimp [L]
    simp_rw [row]
    simp [count]
    field_simp
    ring
  have e : ∀ t : ℝ, 0 < t → 0 ≤ L (fun i => Real.exp (-t * x i)) := by
    intro t ht
    rw [app (fun i => Real.exp (-t * i))]
    exact hypermetric_gaussian_energy D r q w N hs hsize hw hq hd h t ht
  have b := hypermetric_laplace_log x hx L zero e
  rw [app Real.log] at b
  dsimp [L] at b
  linarith only [b]
