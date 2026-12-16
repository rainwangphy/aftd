import AFTD.Prelude

/-!
# corona_two_p2

Topic: graphs   Node: a01e073897f0

Provenance: formalization of a published result. Source: arXiv:2612.24508, Section 1 and Section 3.1

The corona graph corona_two_p2 H of a simple graph H is the graph on vertex set V × Fin 5 obtained by attaching two disjoint pendant paths of length 2 to each vertex of H: for each vertex v of H, (v, 0) is the core vertex, with edges to (v, 1) and (v, 3), and edges from (v, 1) to (v, 2) and (v, 3) to (v, 4), while two core vertices (u, 0) and (v, 0) are adjacent if and only if H.Adj u v.
-/

/-- The corona graph H ⊙ 2P_2 obtained by attaching two pendant paths of length 2 to each vertex of H. -/
def corona_two_p2 {V : Type*} (H : SimpleGraph V) : SimpleGraph (V × Fin 5) := {
  Adj := fun x y =>
    (x.2 = 0 ∧ y.2 = 0 ∧ H.Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ (
      (x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0) ∨
      (x.2 = 1 ∧ y.2 = 2) ∨ (x.2 = 2 ∧ y.2 = 1) ∨
      (x.2 = 0 ∧ y.2 = 3) ∨ (x.2 = 3 ∧ y.2 = 0) ∨
      (x.2 = 3 ∧ y.2 = 4) ∨ (x.2 = 4 ∧ y.2 = 3)))
  symm := ⟨by
    rintro ⟨u, a⟩ ⟨v, b⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h2, h1, H.adj_symm h3⟩
    · right; refine ⟨h1.symm, ?_⟩
      rcases h2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        tauto⟩
  loopless := ⟨by
    rintro ⟨u, a⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact H.loopless.irrefl u h3
    · rcases h2 with (⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩) <;>
        omega⟩
}
