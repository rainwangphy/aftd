import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosLorentzian
import AFTD.Kb.Tcs.HypermetricRatio
import AFTD.Kb.Tcs.HypermetricSignedCard
import AFTD.Kb.Tcs.HypermetricAnchoredPsd
import AFTD.Kb.Tcs.HypermetricLogOffsetBound
import AFTD.Kb.Tcs.HypermetricUnitLogNormalization

/-!
# hypermetric_unit_offset_bound

Topic: combinatorics   Node: 058c35b06b25

Provenance: original. Related work: OP-4383, arXiv:2612.38194, Proposition 4.3 and Theorem 1.8. The paper gives the uniform upper bound (4√3)ˢ. This bound is sensitive to the normalized negative diagonals.

For every natural s ≥ 1 and positive Lorentzian matrix P indexed by Fin (2s+1), take hᵢ=1 if i≤s and −1 otherwise. In Fin (2s) let N consist of indices j with j.val≥s and qⱼ=P(j+1,j+1)/P(0,j+1)². Then 2 log(hypermetric_ratio P h) − 2s log 2 ≤ (∑ⱼ∈N∑ₖ∈N log(qⱼ+qₖ))/s − ∑ⱼ∈N log(2qⱼ), where the double sum is ordered and includes the diagonal.
-/

open Finset in
theorem hypermetric_unit_offset_bound (s : ℕ) (hs : 1 ≤ s)
    (P : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ) (hP : is_pos_lorentzian P) :
    let h : Fin (2 * s + 1) → ℤ := fun i => if i.val ≤ s then 1 else -1
    let N : Finset (Fin (2*s)) := univ.filter fun i => s ≤ i.val
    let q : Fin (2*s) → ℝ := fun i => P i.succ i.succ / (P 0 i.succ)^2
    2 * Real.log (hypermetric_ratio P h) - 2 * s * Real.log 2 ≤
      (∑ j ∈ N, ∑ k ∈ N, Real.log (q j + q k)) / s -
        ∑ j ∈ N, Real.log (2 * q j) := by
  intro h N q
  have cnt := hypermetric_signed_card s
  change N.card = s ∧ Nᶜ.card = s at cnt
  let w := fun i => if i ∈ N then (-1:ℝ) else 1
  let a := fun i j : Fin (2*s) => 2 * P i.succ j.succ / (P 0 i.succ * P 0 j.succ)
  let D : Matrix (Fin (2*s)) (Fin (2*s)) ℝ :=
    Matrix.of fun i j => if i = j ∧ i ∉ N then 0 else a i j
  have pos := hP.2.1
  have hg := hypermetric_anchored_psd P hP 0 Fin.succ N
  have he (i j) (ne : i ≠ j) : D i j = a i j := by simp [D,ne]
  have ha (i j) : 0 < a i j :=
    div_pos (mul_pos (by norm_num) (pos _ _)) (mul_pos (pos _ _) (pos _ _))
  have hd (i) : D i i = if i ∈ N then 2*q i else 0 := by
    by_cases hi : i ∈ N <;> simp [D,a,q,hi,sq,mul_div_assoc]
  have f := hypermetric_log_offset_bound D (fun _ => 1/P 0 0) q w N
    (by omega) (by omega) (fun _ => rfl)
    (fun j _ => div_pos (pos _ _) (pow_pos (pos _ _) _)) hd hg
    (fun i j ne => (he i j ne).symm ▸ ha i j)
  have id : (∑ i, ∑ j ∈ univ.erase i, w i * w j * Real.log (D i j)) =
      ∑ i, ∑ j ∈ univ.erase i, w i * w j * Real.log (a i j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [he i j (mem_erase.mp hj).1.symm]
  rw [id,cnt.1] at f
  exact le_trans (le_of_eq (hypermetric_unit_log_normalization s P hP.1 pos)) f
