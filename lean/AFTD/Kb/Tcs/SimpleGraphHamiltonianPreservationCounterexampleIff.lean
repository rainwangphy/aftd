import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphContractEdge
import AFTD.Kb.Tcs.SimpleGraphIsHamiltonianCycleEdgeSet
import AFTD.Kb.Tcs.SimpleGraphHamiltonianEdgeSetSubset
import AFTD.Kb.Tcs.SimpleGraphHamiltonianDeleteIff
import AFTD.Kb.Tcs.SimpleGraphContractHamiltonianEdge
import AFTD.Kb.Tcs.SimpleGraphShortCycleGoodEdge
import AFTD.Kb.Tcs.SimpleGraphLiftContractedHamiltonianCycle

/-!
# simple_graph_hamiltonian_preservation_counterexample_iff

Topic: graphs   Node: 590f8a6242a0

Provenance: formalization of a published result. Source: arXiv:2612.25268, Proposition 3. Edges are quantified by adjacent endpoints, with the second endpoint contracted into the first. Uniqueness is of undirected edge sets.

Let G be a finite simple undirected Hamiltonian graph of minimum degree at least three. The following two conditions are equivalent. (1) There is no adjacent pair u,v such that both the graph obtained by deleting the edge uv and the simple graph obtained by contracting v into u are Hamiltonian. (2) There exists exactly one undirected edge set of a Hamilton cycle in G and no cycle of G has length equal to its order |V(G)| minus one.
-/

theorem simple_graph_hamiltonian_preservation_counterexample_iff
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, 3 ≤ G.degree v) (hg : G.IsHamiltonian) :
    (∀ u v, G.Adj u v → ¬ ((G.deleteEdges {s(u,v)}).IsHamiltonian ∧
      (simple_graph_contract_edge G u v).IsHamiltonian)) ↔
    (∃! S, simple_graph_is_hamiltonian_cycle_edge_set G S) ∧
      ∀ x, ∀ p : G.Walk x x, p.IsCycle → p.length ≠ Fintype.card V - 1 := by
  obtain ⟨x⟩ := hg.connected.nonempty
  have hn : 4 ≤ Fintype.card V :=
    lt_of_le_of_lt (hd x) (SimpleGraph.degree_lt_card_verts x)
  have h1 : Fintype.card V ≠ 1 := by omega
  constructor
  · intro bad
    have sub {S T} (hs : simple_graph_is_hamiltonian_cycle_edge_set G S)
        (ht : simple_graph_is_hamiltonian_cycle_edge_set G T) : S ⊆ T := by
      rintro ⟨u,v⟩ he
      by_contra h
      exact bad u v (simple_graph_hamiltonian_edge_set_subset hs he)
        ⟨(simple_graph_hamiltonian_delete_iff h1 _).mpr ⟨T,ht,h⟩,
          simple_graph_contract_hamiltonian_edge hn hs he⟩
    constructor
    · obtain ⟨z,q,hq⟩ := hg h1
      have hs : simple_graph_is_hamiltonian_cycle_edge_set G q.edgeSet := ⟨z,q,hq,rfl⟩
      exact ⟨_,hs,fun T ht => Set.Subset.antisymm (sub ht hs) (sub hs ht)⟩
    · intro y p hp hl
      obtain ⟨u,v,h,e⟩ := simple_graph_short_cycle_good_edge hd hg hp hl
      exact bad u v h e
  · rintro ⟨huniq,hlen⟩ u v huv ⟨hd',hc⟩
    obtain ⟨T,ht,he⟩ := (simple_graph_hamiltonian_delete_iff h1 _).mp hd'
    rcases simple_graph_lift_contracted_hamiltonian_cycle hn huv hc with
      ⟨S,hs,hmem⟩|⟨y,p,hp,hl⟩
    · exact he (huniq.unique hs ht ▸ hmem)
    · exact hlen y p hp hl
