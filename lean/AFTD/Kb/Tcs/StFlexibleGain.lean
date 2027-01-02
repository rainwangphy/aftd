import AFTD.Prelude
import AFTD.Kb.Tcs.StFlexibleRotation
import AFTD.Kb.Tcs.StFlexibleRigidity
import AFTD.Kb.Tcs.StLockedPathUnique

/-!
# st_flexible_gain

Topic: graphs   Node: f97e68ec1f84

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let V be a finite type with a Fintype instance, G a simple graph on V, x and y distinct, and P a walk from x to y which is a simple path. Let K,L be sets of vertices (Set V). Every member of K lies on P, both x and y belong to K, and L is contained in the path vertices outside K. There is no P edge joining vertices outside K. Let D be a binary relation V → V → Prop satisfying STPin.Allowed P D. Require that for every u and v on P, D u v implies u belongs to L or v belongs to L. Assume STFlex.Separate P K L D. Let z in K union L be distinct from x,y. For every A of type Set V contained in the set of u outside P or belonging to K union L, assume that if x and y do not belong to A and for every u in A and every v, D u v implies v belongs to A, then the cardinality of A intersect (K union L) is even. Then there exists a simple path Q from x to y strictly longer than P and containing every member of K union L.
-/

open SimpleGraph SimpleGraph.Walk

theorem st_flexible_gain {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (K L : Set V) (hk : ∀ a ∈ K, a ∈ P.support) (hx : x ∈ K) (hy : y ∈ K)
    (hl : L ⊆ {v | v ∈ P.support} \ K)
    (ind : ∀ a ∉ K, ∀ b ∉ K, ¬ P.toSubgraph.Adj a b)
    (D : V → V → Prop) (ok : STPin.Allowed P D)
    (chord : ∀ u ∈ P.support, ∀ v ∈ P.support, D u v → u ∈ L ∨ v ∈ L)
    (sep : STFlex.Separate P K L D)
    (z : V) (hz : z ∈ K ∪ L) (zx : z ≠ x) (zy : z ≠ y)
    (profile : ∀ A : Set V, A ⊆ {u | u ∉ P.support ∨ u ∈ K ∪ L} → x ∉ A → y ∉ A →
      (∀ u ∈ A, ∀ v, D u v → v ∈ A) → Even (A ∩ (K ∪ L)).ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ a ∈ K ∪ L, a ∈ Q.support := by
  have hs : ∀ a ∈ K ∪ L, a ∈ P.support := fun a h => h.elim (hk a) (fun g => (hl g).1)
  obtain ⟨Q,hq,ne,cov,steps⟩ :=
    st_flexible_rotation xy P hp (K ∪ L) hs (Or.inl hx) (Or.inl hy) z hz zx zy D ok profile
  exact ⟨Q,hq,lt_of_not_ge (fun h =>
    ne (st_flexible_rigidity xy P hp K L hk hx hy hl ind D ok chord sep Q hq cov steps h)),cov⟩
