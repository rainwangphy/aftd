import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# directed_weighted_dist_uniform_short_walk

Topic: graphs   Node: 60a292ddb9ca

Provenance: helper lemma. Uniform delay covering argument for OP-3811, arXiv:2612.24508 Proposition 2.1.

At uniform positive delay w, if the directed weighted distance from x to y is at most B − 1 − i with truncated subtraction in the extended naturals, then a walk from x to y has length times w at most B − 1 − i.
-/

theorem directed_weighted_dist_uniform_short_walk {V : Type*} (G : SimpleGraph V) (w : ℕ+) {x y : V}
    {B i : ℕ} (h : directed_weighted_dist G (fun _ => w) x y ≤ (B - 1 - i : ℕ∞)) :
    ∃ p : G.Walk x y, p.length * w.val ≤ B - 1 - i := by
  by_contra! bad
  have h' : ((B - 1 - i + 1 : ℕ) : ℕ∞) ≤ directed_weighted_dist G (fun _ => w) x y := by
    apply le_iInf
    intro p
    simp only [List.map_const', List.sum_replicate, List.length_dropLast,
      SimpleGraph.Walk.length_support, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_le]
    exact bad p
  have hc := h'.trans h
  norm_cast at hc
  omega
