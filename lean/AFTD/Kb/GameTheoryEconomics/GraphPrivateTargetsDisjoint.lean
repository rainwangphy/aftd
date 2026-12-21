import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphPrivateTargets

/-!
# graph_private_targets_disjoint

Topic: equilibria   Node: f7d959e1b64d

Provenance: helper lemma. arXiv:2612.27395 Definition 2.1, helper for Proposition 2.2

Two different first steps at the same vertex have disjoint sets of private targets.
-/

theorem graph_private_targets_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (u v w : Fin n) (hne : v ≠ w) :
    Disjoint (graph_private_targets G L u v) (graph_private_targets G L u w) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (hx.2.2.2 w hy.2.1 hy.2.2.1).symm
