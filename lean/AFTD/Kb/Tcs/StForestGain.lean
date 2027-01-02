import AFTD.Prelude
import AFTD.Kb.Tcs.StOptionalRotation
import AFTD.Kb.Tcs.StGapRigidity

/-!
# st_forest_gain

Topic: graphs   Node: ddce3e466e05

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

In a finite graph let K contain both endpoints and another vertex of an induced path P, omitting independent internal positions. Let D select edges from the path to its exterior. Link positions sharing an exterior D-neighbor. Assume every subset of K avoiding the endpoints and closed under these links in the whole spine has even size. For each nonempty subset J of the omitted positions assume there is a subset A of K closed under links within K with an odd number of path edges from J to A. Then there is a strictly longer simple path with the same ends visiting K.
-/

open SimpleGraph SimpleGraph.Walk

theorem st_forest_gain {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (hi : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v → P.toSubgraph.Adj u v)
    (K : Set V) (hk : ∀ a ∈ K, a ∈ P.support) (hx : x ∈ K) (hy : y ∈ K)
    (z : V) (hz : z ∈ K) (zx : z ≠ x) (zy : z ≠ y)
    (ind : ∀ a ∉ K, ∀ b ∉ K, ¬ P.toSubgraph.Adj a b)
    (D : V → V → Prop) (sym : ∀ ⦃u v⦄, D u v → D v u)
    (edge : ∀ ⦃u v⦄, D u v → G.Adj u v)
    (cross : ∀ ⦃u v⦄, D u v → (u ∈ P.support ↔ v ∉ P.support))
    (profile : STSpin.Profile P K D) (sep : STCount.Separate P K D) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ a ∈ K, a ∈ Q.support := by
  obtain ⟨Q,hq,ne,cov,extra⟩ :=
    st_optional_rotation xy P hp hi K hk hx hy z hz zx zy D sym edge cross profile
  exact ⟨Q,hq,lt_of_not_ge (fun h =>
    ne (st_gap_rigidity xy P hp hi K hk hx hy ind D sep Q hq cov extra h)),cov⟩
