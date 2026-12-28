import AFTD.Prelude

/-!
# even_card_degree_one_of_degrees_in_one_two

Topic: graphs   Node: 65eb36795f40

Provenance: helper lemma. folklore

In any finite simple graph where every vertex has degree 1 or 2, the number of vertices of degree 1 is even.
-/

/-- In any finite graph whose vertex degrees are all 1 or 2, the number of vertices of degree 1 is even. -/
lemma even_card_degree_one_of_degrees_in_one_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 1 ∨ G.degree v = 2) :
    Even (Finset.filter (fun v => G.degree v = 1) Finset.univ).card := by
  have h_eq : Finset.filter (fun v => G.degree v = 1) Finset.univ =
              Finset.filter (fun v => Odd (G.degree v)) Finset.univ :=
    Finset.filter_congr fun v _ => by rcases hdeg v with h | h <;> simp [h]
  rw [h_eq]
  exact G.even_card_odd_degree_vertices
