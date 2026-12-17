import AFTD.Prelude
import AFTD.Kb.Tcs.FigureEightGraph
import AFTD.Kb.Tcs.GraphHasPropertyP

/-!
# not_figure_eight_graph_has_property_p

Topic: graphs   Node: 0ae0989cd757

Provenance: original. Related work: refutes `figure_eight_graph_has_property_p`

The statement `figure_eight_graph_has_property_p` is false: The statement figure_eight_graph_has_property_p claims that for all natural numbers p ≥ 3 and q ≥ 3, the figure-eight graph ∞(p, q) has property (P).

However, this is FALSE whenever p and q are both even, such as p = 4, q = 4.

Theorem: If a simple graph G is bipartite with 2-coloring c : V → Bool, and G has property (P) witnessed by invertible symmetric matrix A with diag(A⁻¹) = 0, then the two color classes must have equal cardinality: |c⁻¹(false)| = |c⁻¹(true)|.
Proof: Let s = c⁻¹(false) and t = c⁻¹(true).
Since A * A⁻¹ = I, we have:
|s| = ∑_{i ∈ s} (A * A⁻¹)_{ii} = ∑_{i ∈ s, k} A_{ik} (A⁻¹)_{ki}.
Since s is an independent set, for i, k ∈ s with i ≠ k, A_{ik} = 0.
For i = k ∈ s, (A⁻¹)_{ii} = 0 by property (P).
Thus all terms with k ∈ s vanish, giving:
|s| = ∑_{i ∈ s, k ∈ t} A_{ik} (A⁻¹)_{ki}.
Similarly, using A⁻¹ * A = I on t:
|t| = ∑_{k ∈ t, i} (A⁻¹)_{ki} A_{ik} = ∑_{k ∈ t, i ∈ s} (A⁻¹)_{ki} A_{ik}.
By commutativity of real multiplication and exchanging sum orders, these two double sums are identical.
Therefore, |s| = |t|.

In particular, no bipartite graph with an odd number of vertices can have property (P).

For the figure-eight graph ∞(4, 4), both cycles C_4 have even length, so ∞(4, 4) is bipartite.
Its vertex set has 4 + 4 - 1 = 7 vertices.
The bipartition has classes of sizes 3 and 4:
c⁻¹(false) = {0, 2, 5} (size 3)
c⁻¹(true) = {1, 3, 4, 6} (size 4).
Since 3 ≠ 4, ∞(4, 4) cannot have property (P).
-/

theorem not_figure_eight_graph_has_property_p : ¬ (∀ (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q), graph_has_property_p (figure_eight_graph p q)) := by
  have property_p_bipartite_card_eq : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (hG : graph_has_property_p G)
      (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v),
      (Finset.univ.filter (fun x => c x == false)).card =
      (Finset.univ.filter (fun x => c x == true)).card := by
    intro V _ _ G hG c hc
    classical
    rcases hG with ⟨A, hAsymm, hAsupp, hAunit, hAdiag⟩
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
    let s := Finset.univ.filter (fun x => c x == false)
    let t := Finset.univ.filter (fun x => c x == true)
    have hst_disj : Disjoint s t := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      simp only [beq_iff_eq] at h1 h2
      rw [h1] at h2
      contradiction
    have hst_union : s ∪ t = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s, t, beq_iff_eq]
      cases c x <;> simp
    have h_ss : ∀ i ∈ s, ∀ k ∈ s, A i k * A⁻¹ k i = 0 := by
      intro i hi k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, beq_iff_eq] at hi hk
      by_cases hik : i = k
      · subst hik
        rw [hAdiag i, mul_zero]
      · have hnc : c i = c k := by rw [hi, hk]
        have hnotadj : ¬ G.Adj i k := fun hadj => (hc i k hadj) hnc
        have hA0 : A i k = 0 := by
          by_contra hne
          exact hnotadj ((hAsupp i k hik).mp hne)
        rw [hA0, zero_mul]
    have h_tt : ∀ k ∈ t, ∀ i ∈ t, A⁻¹ k i * A i k = 0 := by
      intro k hk i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, t, beq_iff_eq] at hk hi
      by_cases hki : k = i
      · subst hki
        rw [hAdiag k, zero_mul]
      · have hnc : c k = c i := by rw [hk, hi]
        have hnotadj : ¬ G.Adj k i := fun hadj => (hc k i hadj) hnc
        have hA0 : A k i = 0 := by
          by_contra hne
          exact hnotadj ((hAsupp k i hki).mp hne)
        have hA_symm_apply : A i k = A k i := by
          have := congrFun (congrFun hAsymm i) k
          simpa [Matrix.transpose_apply] using this.symm
        rw [hA_symm_apply, hA0, mul_zero]
    have h_sum_s : (s.card : ℝ) = ∑ i ∈ s, ∑ k ∈ t, A i k * A⁻¹ k i := by
      have h1 : (s.card : ℝ) = ∑ i ∈ s, (1 : ℝ) := by simp
      rw [h1]
      have h2 : ∀ i ∈ s, (1 : ℝ) = ∑ k, A i k * A⁻¹ k i := by
        intro i _
        have : (1 : Matrix V V ℝ) i i = 1 := Matrix.one_apply_eq i
        rw [← this, ← hAAinv]
        rfl
      rw [Finset.sum_congr rfl h2]
      have hsplit : ∀ i ∈ s, (∑ k, A i k * A⁻¹ k i) = ∑ k ∈ t, A i k * A⁻¹ k i := by
        intro i hi
        have h_univ : (∑ k, A i k * A⁻¹ k i) = (∑ k ∈ s, A i k * A⁻¹ k i) + (∑ k ∈ t, A i k * A⁻¹ k i) := by
          rw [← Finset.sum_union hst_disj, hst_union]
        rw [h_univ]
        have h0 : (∑ k ∈ s, A i k * A⁻¹ k i) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          exact h_ss i hi k hk
        rw [h0, zero_add]
      exact Finset.sum_congr rfl hsplit
    have h_sum_t : (t.card : ℝ) = ∑ k ∈ t, ∑ i ∈ s, A⁻¹ k i * A i k := by
      have h1 : (t.card : ℝ) = ∑ k ∈ t, (1 : ℝ) := by simp
      rw [h1]
      have h2 : ∀ k ∈ t, (1 : ℝ) = ∑ i, A⁻¹ k i * A i k := by
        intro k _
        have : (1 : Matrix V V ℝ) k k = 1 := Matrix.one_apply_eq k
        rw [← this, ← hAinvA]
        rfl
      rw [Finset.sum_congr rfl h2]
      have hsplit : ∀ k ∈ t, (∑ i, A⁻¹ k i * A i k) = ∑ i ∈ s, A⁻¹ k i * A i k := by
        intro k hk
        have h_univ : (∑ i, A⁻¹ k i * A i k) = (∑ i ∈ s, A⁻¹ k i * A i k) + (∑ i ∈ t, A⁻¹ k i * A i k) := by
          rw [← Finset.sum_union hst_disj, hst_union]
        rw [h_univ]
        have h0 : (∑ i ∈ t, A⁻¹ k i * A i k) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact h_tt k hk i hi
        rw [h0, add_zero]
      exact Finset.sum_congr rfl hsplit
    have heq : (s.card : ℝ) = (t.card : ℝ) := by
      rw [h_sum_s, h_sum_t]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact Nat.cast_inj.mp heq
  intro h
  have h44 : graph_has_property_p (figure_eight_graph 4 4) := h 4 4 (by decide) (by decide)
  let c : Fin (4 + 4 - 1) → Bool := fun x =>
    if x.val = 0 ∨ x.val = 2 ∨ x.val = 5 then false else true
  have hc : ∀ u v, (figure_eight_graph 4 4).Adj u v → c u ≠ c v := by
    intro u v
    dsimp [figure_eight_graph, SimpleGraph.fromRel, c]
    revert u v
    decide
  have heq := property_p_bipartite_card_eq (figure_eight_graph 4 4) h44 c hc
  have hfalse : (Finset.univ.filter (fun x => c x == false)).card = 3 := by decide
  have htrue : (Finset.univ.filter (fun x => c x == true)).card = 4 := by decide
  rw [hfalse, htrue] at heq
  revert heq
  decide
