import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricEqualOffsetUpper
import AFTD.Kb.Tcs.HypermetricMatchedWitness
import AFTD.Kb.Tcs.HypermetricRatio
import AFTD.Kb.Tcs.IsPosLorentzian

/-!
# hypermetric_equal_offset_sharp

Topic: combinatorics   Node: 9bdf49e5e7c6

Provenance: original. Related work: OP-4383, exact supremum under equal negative offsets in arXiv:2612.38194 Conjecture 1.6. The lower-bound mechanism occurs in the source, the upper bound uses the projection estimate.

For every natural s≥1 put hᵢ=1 for i=0,…,s and hᵢ=−1 for i=s+1,…,2s. Among the positive Lorentzian real matrices P indexed by Fin (2s+1) for which Pᵢᵢ/P₀ᵢ² has a common value over i>s, the least upper bound of hypermetric_ratio P h is 2ˢ.
-/

open Filter Topology in
theorem hypermetric_equal_offset_sharp (s : ℕ) (hs : 1 ≤ s) :
    let h : Fin (2*s+1) → ℤ := fun i => if i.val ≤ s then 1 else -1
    IsLUB {r : ℝ | ∃ P : Matrix (Fin (2*s+1)) (Fin (2*s+1)) ℝ,
      is_pos_lorentzian P ∧
      (∃ c : ℝ, ∀ i : Fin (2*s+1), s < i.val → P i i / (P 0 i)^2 = c) ∧
      r = hypermetric_ratio P h} ((2:ℝ)^s) := by
  intro h
  constructor
  · rintro r ⟨P,hP,⟨c,hc⟩,rfl⟩
    exact hypermetric_equal_offset_upper s hs P hP c hc
  · intro b hb
    let f := fun t : ℝ => ((2-t)/(1+t-t^2))^s
    have cont : ContinuousAt f 0 := by
      unfold f
      fun_prop (disch := norm_num)
    have lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (2^s)) := by
      have e : f 0 = 2^s := by simp [f]
      rw [← e]
      exact cont.continuousWithinAt
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    obtain ⟨P,hP,hc,eq⟩ := hypermetric_matched_witness s hs t ht ht'
    exact hb ⟨P,hP,⟨_,hc⟩,eq.symm⟩
