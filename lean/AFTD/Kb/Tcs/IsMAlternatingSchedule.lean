import AFTD.Prelude

/-!
# is_m_alternating_schedule

Topic: data_structures   Node: 70a63ba17e05

Provenance: formalization of a published result. Source: arXiv:2612.27990, Section 2

For a simple graph H with decidable equality on vertices and parts L, R : Finset V, a list σ : List V is an m-alternating inspection schedule if every vertex in R appears at least once in σ, and for every edge uv with u ∈ L and v ∈ R, the sublist of σ restricted to elements in {u, v} equals the list (List.replicate (m - 1) [v, u]).flatten ++ [v].
-/

/-- An inspection schedule σ is m-alternating for a bipartite graph H with parts L and R if every right vertex appears in σ and for every edge uv with u ∈ L and v ∈ R, the sublist of σ on {u, v} equals (vu)^{m-1}v. -/
def is_m_alternating_schedule {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (L R : Finset V) (m : ℕ) (σ : List V) : Prop :=
  (∀ v ∈ R, v ∈ σ) ∧
  ∀ ⦃u v : V⦄, u ∈ L → v ∈ R → H.Adj u v →
    σ.filter (fun x => x = u ∨ x = v) = (List.replicate (m - 1) [v, u]).flatten ++ [v]
