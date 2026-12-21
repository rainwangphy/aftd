import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphPrivateTargets

/-!
# graph_private_targets_subset_ball

Topic: equilibria   Node: e3a236c30228

Provenance: helper lemma. arXiv:2612.27395 Definition 2.1, helper for Proposition 2.2

Every private target seen via v is in the open graph ball of radius L at v.
-/

theorem graph_private_targets_subset_ball {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (u v : Fin n) :
    graph_private_targets G L u v ⊆ G.ball v (L : ENat) := by
  intro x hx
  rw [SimpleGraph.mem_ball, SimpleGraph.edist_comm]
  have h : G.edist v x + 1 = (L : ENat) := hx.2.2.1
  have hn : G.edist v x ≠ ⊤ := by
    intro he
    simp [he] at h
  rw [← h]
  exact ENat.lt_add_one_iff hn |>.mpr le_rfl
