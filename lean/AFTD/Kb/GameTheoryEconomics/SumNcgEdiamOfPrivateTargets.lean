import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphPrivateTargets

/-!
# sum_ncg_ediam_of_private_targets

Topic: equilibria   Node: 521394642fe1

Provenance: helper lemma. arXiv:2612.27395 Proposition 2.2, helper for Proposition 2.2

If n ≥ 2, d > 0, the extended diameter is at most L and each ordered edge has at least (15/16)d^(L−1) private targets, the extended diameter is L.
-/

theorem sum_ncg_ediam_of_private_targets {n d L : ℕ} (G : SimpleGraph (Fin n))
    (hn : 2 ≤ n) (hd : 0 < d) (hdiam : G.ediam ≤ (L : ENat))
    (hpriv : ∀ u v, G.Adj u v →
      (15 / 16 : ℝ) * (d : ℝ) ^ (L - 1) ≤ ((graph_private_targets G L u v).ncard : ℝ)) : G.ediam = (L : ENat) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hne : G ≠ ⊥ := by
    intro he
    rw [he, SimpleGraph.ediam_bot] at hdiam
    simp at hdiam
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  have hp : 0 < ((graph_private_targets G L u v).ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) (hpriv u v huv)
  have hc : 0 < (graph_private_targets G L u v).ncard := by exact_mod_cast hp
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hc.ne'
  exact le_antisymm hdiam (hx.1 ▸ (SimpleGraph.edist_le_ediam (G := G) (u := u) (v := x)))
