import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583NewtonCosh
import AFTD.Kb.Tcs.Op3583RadialSlopeSign
import AFTD.Kb.Tcs.Op3583DdHasDerivAt
import AFTD.Kb.Tcs.Op3583Dd
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# op3583_radial_transfer

Topic: combinatorics   Node: 72045023bcd2

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

For a positive family G whose logarithmic derivatives satisfy the indicated bounds and differential equation, the Newton tests on w imply nonnegativity of the displayed weighted sum of squared differences divided by products at any X,Y ≥ 1.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_radial_transfer (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (b : ℝ) (hb : 2*(p : ℝ)-1 ≤ b)
    (G y : ℝ → ℕ → ℝ)
    (hpos : ∀ t ≥ 1, ∀ j ≤ p, 0 < G t j)
    (hG : ∀ t ≥ 1, ∀ j ≤ p, HasDerivAt (fun u => Real.log (G u j)) (y t j) t)
    (hy : ∀ t > 1, ∀ j ≤ p, 0 ≤ y t j ∧ y t j ≤ (j : ℝ)/t)
    (hode : ∀ t > 1, ∀ j ≤ p, HasDerivAt (fun u => y u j)
      (b*t/(t^2-1)*y t j - y t j*y t j - (t^2-1)⁻¹*x j) t)
    (w : ℕ → ℝ)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l))
    (X Y : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    0 ≤ ∑ j ∈ range (p+1), w j * ((G X j - G Y j)^2 / (G X j * G Y j)) := by
  wlog hXY : Y ≤ X generalizing X Y
  · have hs := this Y X hY hX (le_of_not_ge hXY)
    apply hs.trans_eq
    apply sum_congr rfl
    intro j _
    rw [sub_sq_comm,mul_comm (G Y j)]
  let L := fun (t : ℝ) j => Real.log (G t j)
  have hf (n i : ℕ) (h : i+n ≤ p) :
      0 ≤ op3583_dd x n i (L X - L Y) := by
    have hd (t : ℝ) (ht : 1 ≤ t) :
        HasDerivAt (fun u => op3583_dd x n i (L u)) (op3583_dd x n i (y t)) t :=
      op3583_dd_hasDerivAt x L (y t) p t (hG t ht) i n h
    rw [map_sub,sub_nonneg]
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ))
      (f := fun u => op3583_dd x n i (L u)) _ _ _ hY hX hXY
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici,Set.mem_Ioi] at ht
      rw [(hd t ht.le).deriv]
      exact op3583_radial_slope_sign x p hx b hb y hy hode n i h t ht
  have hs := op3583_newton_cosh x p hx w (L X - L Y) hw hf
  apply (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hs).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ p := by have := mem_range.mp hj; omega
  have h1 := hpos X hX j hj'
  have h2 := hpos Y hY j hj'
  rw [Pi.sub_apply]
  dsimp only [L]
  rw [← Real.log_div h1.ne' h2.ne',Real.cosh_log (div_pos h1 h2),inv_div]
  field_simp
  ring
