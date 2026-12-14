import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_induced_core_noncubic_edges_do_not_increase

Topic: graphs   Node: dcd88bde8f4c

Provenance: helper lemma.

Passing to a 2-immune induced core of order at least two cannot increase the number of edges joining noncubic vertices.
-/

open scoped Classical in
theorem two_immune_induced_core_noncubic_edges_do_not_increase {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (many : 2 ≤ S.card) (imm : graph_is_d_immune (G.induce (S : Set V)) 2) : let K := G.induce (S : Set V); (K.between {v | K.degree v ≠ 3} {v | K.degree v ≠ 3}).edgeFinset.card ≤ (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset.card := by
  classical
  dsimp
  let K := G.induce (S : Set V)
  let A : Set (S : Set V) := {v | K.degree v ≠ 3}
  let B : Set V := {v | G.degree v ≠ 3}
  let f : (S : Set V) ↪ V := Function.Embedding.subtype (fun x => x ∈ (S : Set V))
  have hB : ∀ v : (S : Set V), v ∈ A → (f v : V) ∈ B := by
    intro v hv
    dsimp [A, B, f, K] at hv ⊢
    intro h3
    have hmin : 3 ≤ (G.induce (S : Set V)).degree v :=
      two_immune_min_degree_ge_three (G.induce (S : Set V)) imm (by simpa using many) v
    let hom : (G.induce (S : Set V)) →g G :=
      { toFun := fun x => (x : V)
        map_rel' := by
          intro a b hab
          exact (SimpleGraph.induce_adj).mp hab }
    let c : (G.induce (S : Set V)).Copy G :=
      { toHom := hom
        injective' := by
          intro a b h
          exact Subtype.ext h }
    have hle : (G.induce (S : Set V)).degree v ≤ G.degree (v : V) := c.degree_le v
    omega
  have hle : (K.between A A).map f ≤ G.between B B := by
    intro x y hxy
    rw [SimpleGraph.map_adj'] at hxy
    rcases hxy with ⟨hne, a, b, hab, hax, hby⟩
    subst x
    subst y
    rw [SimpleGraph.between_adj] at hab ⊢
    rcases hab with ⟨hK, hA | hA⟩
    · exact ⟨(SimpleGraph.induce_adj).mp hK, Or.inl ⟨hB a hA.1, hB b hA.2⟩⟩
    · exact ⟨(SimpleGraph.induce_adj).mp hK, Or.inr ⟨hB a hA.1, hB b hA.2⟩⟩
  calc
    (K.between A A).edgeFinset.card = ((K.between A A).map f).edgeFinset.card := by
      rw [SimpleGraph.card_edgeFinset_map]
    _ ≤ (G.between B B).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
