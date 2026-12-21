import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumNcgAgentCost
import AFTD.Kb.GameTheoryEconomics.SumNcgInducedGraph
import AFTD.Kb.GameTheoryEconomics.GraphDistSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# sum_ncg_social_cost_of_volume

Topic: equilibria   Node: e2df51ddc952

Provenance: helper lemma. arXiv:2612.27395 Section 2, after Proposition 2.2, helper for Proposition 2.2

If each open L-ball has at most (1+2/d)d^(L−1) vertices, every legal profile inducing G at every positive price has social cost at least nL(n−(1+2/d)d^(L−1)).
-/

theorem sum_ncg_social_cost_of_volume {n d L : ℕ} (G : SimpleGraph (Fin n))
    (hvol : ∀ z, ((G.ball z (L : ENat)).ncard : ℝ) ≤ (1 + 2 / (d : ℝ)) * (d : ℝ) ^ (L - 1)) :
    ∀ (S : Fin n → Finset (Fin n)), (∀ u, u ∉ S u) → sum_ncg_induced_graph S = G →
      ∀ α : ℝ, 0 < α →
        ENNReal.ofReal ((n : ℝ) * L * (n - (1 + 2 / (d : ℝ)) * (d : ℝ) ^ (L - 1))) ≤
          ∑ u, sum_ncg_agent_cost α S u := by
  classical
  intro S _ hG α _
  let K := (1 + 2 / (d : ℝ)) * (d : ℝ) ^ (L - 1)
  have each (u : Fin n) :
      ENNReal.ofReal ((L : ℝ) * (n - K)) ≤ sum_ncg_agent_cost α S u := by
    let A := G.ball u (L : ENat)
    have hcard : A.ncard + Aᶜ.ncard = n := by
      simpa using Set.ncard_add_ncard_compl A
    have hc : (A.ncard : ℝ) + Aᶜ.ncard = n := by exact_mod_cast hcard
    have ht : (n : ℝ) - K ≤ (Aᶜ.ncard : ℝ) := by
      have : (A.ncard : ℝ) ≤ K := hvol u
      linarith
    unfold sum_ncg_agent_cost
    rw [hG]
    apply le_trans _ (le_add_self)
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg L))).trans
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, Set.ncard_eq_toFinset_card', mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ Aᶜ.toFinset))
    apply Finset.sum_le_sum
    intro x hx
    have he : (L : ENat) ≤ G.edist x u :=
      le_of_not_gt (fun h => (Set.mem_toFinset.mp hx) (SimpleGraph.mem_ball.mpr h))
    rw [SimpleGraph.edist_comm] at he
    simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono he
  have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ => each u)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact h
