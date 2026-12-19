import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# OfflineOrientationSequence

Topic: data_structures   Node: 887bb4ca96b3

Provenance: formalization of a published result. Source: arXiv:2612.27990, Section 2

For a simple graph H on a finite type V with decidable equality and adjacency, subsets L, R : Finset V, an inspection schedule σ : List V, and an outdegree bound b : ℕ, an OfflineOrientationSequence consists of a time horizon T = 2 * H.edgeFinset.card, edge snapshots E_t : Fin (T + 1) → Finset (Sym2 V) such that each E_t t ⊆ H.edgeFinset, boolean orientations O : Fin (T + 1) → V → V → Bool directing each edge in E_t t in exactly one direction (and no edges outside E_t t) with outdegree at most b at each step, a monotone inspection time map τ : Fin σ.length → Fin (T + 1), and a condition that every edge uv in H with u ∈ L and v ∈ R remains present in E_t t for all time steps t between any two occurrences of v in σ.
-/

/-- An offline orientation sequence with outdegree bound b for the dynamic graph induced by an inspection schedule on a bipartite graph H. -/
structure OfflineOrientationSequence {V : Type*} [DecidableEq V] [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (L R : Finset V) (σ : List V) (b : ℕ) where
  T : ℕ
  hT : T = 2 * H.edgeFinset.card
  E_t : Fin (T + 1) → Finset (Sym2 V)
  E_subset : ∀ t, E_t t ⊆ H.edgeFinset
  O : Fin (T + 1) → V → V → Bool
  orient_adj : ∀ (t : Fin (T + 1)) (u v : V),
    s(u, v) ∈ E_t t → (O t u v = true ∧ O t v u = false ∨ O t v u = true ∧ O t u v = false)
  orient_not_adj : ∀ (t : Fin (T + 1)) (u v : V),
    s(u, v) ∉ E_t t → O t u v = false
  outdegree_le : ∀ (t : Fin (T + 1)) (v : V),
    (Finset.univ.filter (fun w => O t v w = true)).card ≤ b
  τ : Fin σ.length → Fin (T + 1)
  hτ_mono : Monotone τ
  edge_present : ∀ ⦃u v : V⦄, u ∈ L → v ∈ R → H.Adj u v →
    ∀ (i j : Fin σ.length), σ.get i = v → σ.get j = v →
      ∀ (t : Fin (T + 1)), τ i ≤ t → t ≤ τ j → s(u, v) ∈ E_t t
