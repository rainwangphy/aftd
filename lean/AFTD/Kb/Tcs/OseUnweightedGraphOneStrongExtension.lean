import AFTD.Prelude
import AFTD.Kb.Tcs.OseUnitStepOneStrongNormPreservingExtension
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_unweighted_graph_one_strong_extension

Topic: algorithms   Node: 29e8d336e4a0

Provenance: original. Related work: Related work: arXiv:2611.08546, sections 2, 3 and 6; OP-1304. Unweighted graph metric restriction.

For any connected unweighted simple graph whose vertex metric is its shortest-path distance, every K-Lipschitz map from any one-strongly Euclidean subset of vertices to a complete real Hilbert space extends to all vertices with the same Lipschitz bound K.
-/

open scoped NNReal

theorem ose_unweighted_graph_one_strong_extension
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (G : SimpleGraph X) (hG : G.Connected) (hd : ∀ a b : X, dist a b = (G.dist a b : ℝ))
    (U : Set X) (hU : IsOneStronglyEuclidean U) (K : ℝ≥0) (f : U → F) (hf : LipschitzWith K f) :
    ∃ g : X → F, LipschitzWith K g ∧ ∀ u : U, g u = f u := by
  apply ose_unit_step_one_strong_norm_preserving_extension (fun a b => ⟨G.dist a b,hd a b⟩) _ U hU K f hf
  intro a b hab
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist a b
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ v _ hav rem =>
      have ha : G.dist a v = 1 := G.dist_eq_one_iff_adj.mpr hav
      have hb := hG.dist_triangle (u := a) (v := v) (w := b)
      have hrem := G.dist_le rem
      simp only [SimpleGraph.Walk.length_cons] at hp
      refine ⟨v,by rw [hd,ha]; norm_num,?_⟩
      rw [hd,hd,G.dist_comm (u := b) (v := v)]
      exact_mod_cast (show G.dist a b = 1 + G.dist v b by omega)
