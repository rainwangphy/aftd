import AFTD.Prelude

/-!
# comparison_weights_fit_open_interval

Topic: algorithms   Node: 7534d5e2415a

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; separated-interval comparison adversary.

Any finite real-valued input can be mapped into any nonempty open interval by a positive affine transformation.
-/

open scoped Classical
open Finset

theorem comparison_weights_fit_open_interval {m : ℕ} (v : Fin m → ℝ) (lo hi : ℝ)
    (hlh : lo < hi) : ∃ a b : ℝ, 0 < a ∧ ∀ i, lo < a * v i + b ∧ a * v i + b < hi := by
  let S : ℝ := ∑ i, |v i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have bound (i : Fin m) : |v i| ≤ S := by
    exact Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  let a : ℝ := (hi-lo)/(2*(S+1))
  let b : ℝ := (hi+lo)/2
  have hden : 0 < 2*(S+1) := by linarith
  have ha : 0 < a := div_pos (by linarith) hden
  have hm : a*(S+1)=(hi-lo)/2 := by
    dsimp [a]
    field_simp
    <;> ring
  refine ⟨a,b,ha,fun i => ?_⟩
  have low : -S ≤ v i := (abs_le.mp (bound i)).1
  have high : v i ≤ S := (abs_le.mp (bound i)).2
  have lo' := mul_le_mul_of_nonneg_left low (le_of_lt ha)
  have hi' := mul_le_mul_of_nonneg_left high (le_of_lt ha)
  dsimp [b]
  constructor <;> nlinarith
