import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphWeight

/-!
# hypergraph_weight_smul

Topic: combinatorics   Node: 3fc614152a6d

Provenance: helper lemma. arXiv:2612.05804 Lemma 7

For an r-uniform hypergraph G and scalar c ∈ ℝ, scaling vertex weights by c scales the hypergraph weight by c^r.
-/

/-- Scaling vertex weights by c scales the weight of an r-uniform hypergraph by c^r. -/
theorem hypergraph_weight_smul {V : Type*} (r : ℕ) (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = r) (c : ℝ) (w : V → ℝ) : hypergraph_weight G (fun v => c * w v) = c ^ r * hypergraph_weight G w := by
  unfold hypergraph_weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  rw [hG e he]
