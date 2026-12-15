import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# signed_cube_obstruction

Topic: graphs   Node: d3d3aefc14d7

Provenance: formalization of a published result. Source: OP-3587

A bidirected multigraph G on vertex type V and edge type E admits the signed cube obstruction if there exist a surjective assignment P : V → (Fin 3 → Bool), partitioning V into eight nonempty parts indexed by the 3-cube, and a vertex switching θ : V → ℤ taking values in {-1, 1}, such that: (1) each fiber of P induces a connected subgraph; (2) every edge internal to a fiber has switched sign 1 (is positive); (3) for any two cube vertices differing in exactly one coordinate, there is a unique edge between their fibers, and there are no other inter-fiber edges; and (4) for each coordinate i ∈ Fin 3 and boolean b, the four inter-fiber edges lying on the square face where coordinate i has value b have the product of their switched edge signs equal to -1.
-/

/-- The signed cube obstruction for a bidirected multigraph. -/
def signed_cube_obstruction {V E : Type*} (G : BidirectedMultigraph V E) : Prop :=
  let cube_adj (c₁ c₂ : Fin 3 → Bool) : Prop := ∃! i : Fin 3, c₁ i ≠ c₂ i
  ∃ (P : V → Fin 3 → Bool) (θ : V → ℤ),
    (∀ v, θ v = 1 ∨ θ v = -1) ∧
    Function.Surjective P ∧
    (∀ c : Fin 3 → Bool, ∀ u v : V, P u = c → P v = c →
      Relation.ReflTransGen (fun x y =>
        (∃ e : E, (G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)) ∧
        P x = c ∧ P y = c) u v) ∧
    (∀ e : E, P (G.src e) = P (G.tgt e) →
      θ (G.src e) * θ (G.tgt e) * (- G.srcDir e * G.tgtDir e) = 1) ∧
    (∀ c₁ c₂ : Fin 3 → Bool, cube_adj c₁ c₂ →
      ∃! e : E, (P (G.src e) = c₁ ∧ P (G.tgt e) = c₂) ∨ (P (G.src e) = c₂ ∧ P (G.tgt e) = c₁)) ∧
    (∀ e : E, P (G.src e) ≠ P (G.tgt e) →
      cube_adj (P (G.src e)) (P (G.tgt e))) ∧
    (∀ (i : Fin 3) (b : Bool),
      ∃ e₁ e₂ e₃ e₄ : E,
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄ ∧
        (∀ e : E, (P (G.src e) ≠ P (G.tgt e) ∧
          P (G.src e) i = b ∧ P (G.tgt e) i = b) ↔
          (e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄)) ∧
        (θ (G.src e₁) * θ (G.tgt e₁) * (- G.srcDir e₁ * G.tgtDir e₁)) *
        (θ (G.src e₂) * θ (G.tgt e₂) * (- G.srcDir e₂ * G.tgtDir e₂)) *
        (θ (G.src e₃) * θ (G.tgt e₃) * (- G.srcDir e₃ * G.tgtDir e₃)) *
        (θ (G.src e₄) * θ (G.tgt e₄) * (- G.srcDir e₄ * G.tgtDir e₄)) = -1)
