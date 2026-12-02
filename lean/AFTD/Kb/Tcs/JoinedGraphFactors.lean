import AFTD.Prelude

/-!
# joined_graph_factors

Topic: algorithms   Node: a7b708b94e47

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

If two vertex embeddings meet in at most one vertex, pulling back the union of their mapped simple graphs along either embedding recovers that factor.
-/

open scoped Classical

private lemma joined_graph_first_factor_1390 {X Y Z : Type*}
    (G1 : SimpleGraph X) (G2 : SimpleGraph Y) (f : X ↪ Z) (g : Y ↪ Z) (r : Z)
    (overlap : ∀ x y, f x = g y → f x = r) :
    (G1.map f ⊔ G2.map g).comap f = G1 := by
  have noR (x y : X) : ¬(G2.map g).Adj (f x) (f y) := by
    intro h
    obtain ⟨u,v,hu,eu,ev⟩ := (SimpleGraph.map_adj g G2 (f x) (f y)).mp h
    have ex : f x = r := overlap x u eu.symm
    have ey : f y = r := overlap y v ev.symm
    exact h.ne (ex.trans ey.symm)
  ext x y
  change ((G1.map f).Adj (f x) (f y) ∨ (G2.map g).Adj (f x) (f y)) ↔ G1.Adj x y
  have h : (G1.map f).Adj (f x) (f y) ↔ G1.Adj x y := by
    simpa using (SimpleGraph.Embedding.map f G1).map_adj_iff (v := x) (w := y)
  rw [h]
  exact or_iff_left (noR x y)

private lemma joined_graph_second_factor_1390 {X Y Z : Type*}
    (G1 : SimpleGraph X) (G2 : SimpleGraph Y) (f : X ↪ Z) (g : Y ↪ Z) (r : Z)
    (overlap : ∀ x y, f x = g y → f x = r) :
    (G1.map f ⊔ G2.map g).comap g = G2 := by
  have reverse : ∀ y x, g y = f x → g y = r := by
    intro y x h
    rw [h]
    exact overlap x y h.symm
  simpa [sup_comm] using joined_graph_first_factor_1390 G2 G1 g f r reverse

theorem joined_graph_factors {X Y Z : Type*}
    (G1 : SimpleGraph X) (G2 : SimpleGraph Y) (f : X ↪ Z) (g : Y ↪ Z) (r : Z)
    (overlap : ∀ x y, f x = g y → f x = r) :
    (G1.map f ⊔ G2.map g).comap f = G1 ∧
      (G1.map f ⊔ G2.map g).comap g = G2 :=
  ⟨joined_graph_first_factor_1390 G1 G2 f g r overlap,
   joined_graph_second_factor_1390 G1 G2 f g r overlap⟩
