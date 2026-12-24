import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsOriented
import AFTD.Kb.Tcs.DigraphIsVertexTransitive
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.DigraphIsSubgraphOf
import AFTD.Kb.Tcs.DigraphOrientedCompletionOfDistinctDifferences
import AFTD.Kb.Tcs.CyclicDistinctDifferencesPrime

/-!
# digraph_oriented_cyclic_completion_quadratic

Topic: graphs   Node: a050cf184508

Provenance: original. Related work: OP-297, Question 4.2 of arXiv:2610.18600, https://arxiv.org/html/2610.18600v1 . The paper suggests a cyclic ordering and gives no quantitative completion bound there. This answers the polynomial upper bound part only. The undirected precedent is Sidon Sets in Groups and Induced Subgraphs of Cayley Graphs, Proposition 3.1, https://real.mtak.hu/110564/1/1-s2.0-S0195669885800019-main.pdf . The classical cyclic labels are from A Complete Annotated Bibliography of Work Related to Sidon Sequences, §3.2, https://plouffe.fr/OEIS/citations/www.combinatorics.org_ds11.pdf . The application here keeps orientations and gives an induced cyclic host without assuming connectedness.

Let V be a finite type, G a digraph on V with digraph_is_oriented G, and k = Fintype.card V > 0. There exists a natural n with 0 < n and n ≤ 2 * k * (2 * k - 1), such that if k = 1 then n = 1, and there exists a digraph H on ZMod n satisfying all the following. H is oriented and vertex-transitive, G occurs in H as an induced copy (digraph_has_induced_copy G H) and as a subgraph (digraph_is_subgraph_of G H), and for every x,y,t in ZMod n, H.Adj (x+t) (y+t) holds if and only if H.Adj x y holds.
-/

theorem digraph_oriented_cyclic_completion_quadratic
    {V : Type*} [Fintype V] (G : Digraph V) (hG : digraph_is_oriented G)
    (hk : 0 < Fintype.card V) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2 * Fintype.card V * (2 * Fintype.card V - 1) ∧
      (Fintype.card V = 1 → n = 1) ∧
      ∃ H : Digraph (ZMod n), digraph_is_oriented H ∧ digraph_is_vertex_transitive H ∧
        digraph_has_induced_copy G H ∧ digraph_is_subgraph_of G H ∧
        ∀ x y t : ZMod n, H.Adj (x + t) (y + t) ↔ H.Adj x y := by
  by_cases one : Fintype.card V = 1
  · have ss := Fintype.card_le_one_iff.mp one.le
    let f : V ↪ ZMod 1 := ⟨fun _ => 0, fun a b _ => ss a b⟩
    refine ⟨1, by decide, by rw [one]; decide, fun _ => rfl, ?_⟩
    exact digraph_oriented_completion_of_distinct_differences G hG f
      (fun a b _ _ h => (h (ss a b)).elim)
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul _ hk.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card V ≤ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨f, hsep⟩ := cyclic_distinct_differences_prime p
  refine ⟨p * (p - 1), Nat.mul_pos hp.pos (by omega),
    Nat.mul_le_mul hpk (Nat.sub_le_sub_right hpk 1), fun h => (one h).elim, ?_⟩
  apply digraph_oriented_completion_of_distinct_differences G hG (g.trans f)
  intro a b c d hab he
  obtain ⟨hac,hbd⟩ := hsep (g a) (g b) (g c) (g d) (g.injective.ne hab) he
  exact ⟨g.injective hac, g.injective hbd⟩
