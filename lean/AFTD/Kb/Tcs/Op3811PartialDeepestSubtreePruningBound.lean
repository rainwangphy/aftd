import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DeepestSubtreePruningCapacity
import AFTD.Kb.Tcs.Op3811PartialElementaryUpperBoundSmallDelays
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# op_3811_partial_deepest_subtree_pruning_bound

Topic: graphs   Node: b6ee736a44e8

Provenance: formalization of a published result. Source: arXiv:2612.24508 Lemma 4.1

Let T be a finite tree on vertex type V with uniform delay W ∈ {2, 3, 4}, and let k ≥ 1 be an integer such that the order |V| is at most the pruning capacity deepest_subtree_pruning_capacity k W. Then the vertex-weighted burning number satisfies bw(T) ≤ k.
-/

lemma op_3811_partial_deepest_subtree_pruning_bound_sum_rev_eq (k W : ℕ) :
    ∑ i : Fin k, ((k - 1 - i.val) / W + 1) = deepest_subtree_pruning_capacity k W := by
  dsimp [deepest_subtree_pruning_capacity]
  rw [← Fin.sum_univ_eq_sum_range (fun i => i / W + 1)]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : (Fin.revPerm i : ℕ) = k - (i.val + 1) := rfl
  have h2 : k - 1 - (Fin.revPerm i : ℕ) = i.val := by
    have := i.is_lt
    omega
  rw [h2]

/-- Deepest-subtree pruning bound (Lemma 4.1 of arXiv:2612.24508) for small delays W ∈ {2, 3, 4}: if deepest_subtree_pruning_capacity k W ≥ |V(T)|, then b_W(T) ≤ k. -/
theorem op_3811_partial_deepest_subtree_pruning_bound
    {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (W : ℕ+) (hw_max : W ∈ ({2, 3, 4} : Set ℕ+))
    (k : ℕ) (hk : 1 ≤ k)
    (hcap : Fintype.card V ≤ deepest_subtree_pruning_capacity k (W : ℕ)) :
    vertex_weighted_burning_number T (fun _ => W) ≤ k := by
  classical
  set n : ℕ := Fintype.card V with hn
  have hcover : ∃ x : Fin k → V, ∀ v : V, ∃ i : Fin k,
      T.dist (x i) v ≤ (k - 1 - i.val) / (W : ℕ) := by
    obtain ⟨x, hx⟩ := op_3811_partial_elementary_upper_bound_small_delays_cover_aux
      (V := V) hT n (Finset.univ) (by simp [hn])
      k (fun i : Fin k => (k - 1 - i.val) / (W : ℕ))
      (by
        intro i j hij
        have hij' : i.val ≤ j.val := hij
        exact Nat.div_le_div_right (by omega))
      (by
        have hcard : (Finset.univ : Finset V).card = n := by simp [hn]
        rw [hcard]
        rw [op_3811_partial_deepest_subtree_pruning_bound_sum_rev_eq]
        exact hcap)
      (by
        intro u _ v _
        obtain ⟨q⟩ := hT.connected u v
        refine ⟨q.toPath, (q.toPath).isPath, ?_⟩
        intro z _
        exact Finset.mem_univ z)
    exact ⟨x, fun v => hx v (Finset.mem_univ v)⟩
  obtain ⟨x, hx⟩ := hcover
  refine Nat.sInf_le ?_
  refine ⟨x, ?_⟩
  intro v
  obtain ⟨i, hi⟩ := hx v
  refine ⟨i, ?_⟩
  have hdw : directed_weighted_dist T (fun _ => W) (x i) v ≤ (((W : ℕ) * T.dist (x i) v : ℕ) : ℕ∞) :=
    op_3811_partial_elementary_upper_bound_small_delays_dw_le T hT.connected (fun _ => W) (W : ℕ)
      (fun u => le_rfl) (x i) v
  have hmul : (W : ℕ) * T.dist (x i) v ≤ k - 1 - i.val := by
    have h2 : (W : ℕ) * (T.dist (x i) v) ≤ (W : ℕ) * ((k - 1 - i.val) / (W : ℕ)) :=
      Nat.mul_le_mul_left (W : ℕ) hi
    have h3 : (W : ℕ) * ((k - 1 - i.val) / (W : ℕ)) ≤ k - 1 - i.val :=
      Nat.mul_div_le (k - 1 - i.val) (W : ℕ)
    omega
  calc directed_weighted_dist T (fun _ => W) (x i) v ≤ (((W : ℕ) * T.dist (x i) v : ℕ) : ℕ∞) := hdw
    _ ≤ ((k - 1 - i.val : ℕ) : ℕ∞) := by exact_mod_cast hmul
    _ = (k : ℕ∞) - 1 - (i.val : ℕ∞) :=
      op_3811_partial_elementary_upper_bound_small_delays_cast_fin_eq k i
