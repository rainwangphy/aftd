import AFTD.Prelude
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.CutVertexIffMemberOfTwoMaximalBlocks
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutRootedBridgePrefixStructure
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutAntipodalBlockPath

/-!
# not_cut_minimizer_has_terminal_prefix

Topic: graphs   Node: 4939367f0906

Provenance: original. Related work: refutes `cut_minimizer_has_terminal_prefix`

The statement `cut_minimizer_has_terminal_prefix` is false: Counterexample: n = 1, c = 1, G = ⊥ (the unique simple graph on `Fin 1`).

* `1 ≤ 1` holds.
* `G.Connected` holds: `Preconnected` is trivial on a subsingleton and `Fin 1` is nonempty.
* `cut_vertex_count G = 1`: on `Fin 1`, `{v}ᶜ` is empty for the only `v`, and the induced graph on the empty type is not `SimpleGraph.Connected` (its `nonempty` field fails), so the whole vertex set is a "cut vertex".
* `hmin` holds trivially: every `H : SimpleGraph (Fin 1)` equals `⊥`, so the inequality is reflexive (`cut_vertex_count H = c` is even irrelevant).
* `Nonempty (CutRootTransfer1491.Pendant G)` is false: a `Pendant` consists of `a ≥ 2`, `l`, and an embedding `(terminalPrefix a ha l).graph ↪g ⊥`, which is an injective map from a vertex type of cardinality `a + l ≥ 2` (lemma `cut_rooted_bridge_prefix_structure`) into `Fin 1`; impossible.

So the statement fails for a single-vertex graph; the paper's lemma evidently assumes an order at least three (for n = 2 the hypotheses `1 ≤ c` and `cut_vertex_count G = c` are already contradictory, since the only connected graph on `Fin 2` is `K_2` with zero cut vertices).

Evidence that the intended range is fine: an exhaustive computation over all connected graphs on up to 8 vertices (experiment 52883) shows that for every n ∈ {3,…,8} and every feasible c ≥ 1 the minimizer of `connected_vertex_subset_count` (with fixed order and cut-vertex count) is unique and does contain a pendant terminal prefix.
-/

theorem not_cut_minimizer_has_terminal_prefix : ¬ (∀ (n c : ℕ) (G : SimpleGraph (Fin n))
    (hc : 1 ≤ c) (hg : G.Connected) (hcut : cut_vertex_count G = c)
    (hmin : ∀ H : SimpleGraph (Fin n), H.Connected → cut_vertex_count H = c →
      connected_vertex_subset_count G ≤ connected_vertex_subset_count H), Nonempty (CutRootTransfer1491.Pendant G)) := by
  intro h
  have hbot : (⊥ : SimpleGraph (Fin 1)).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨0⟩⟩
    intro v w
    have hvw : v = w := Subsingleton.elim v w
    subst hvw
    exact SimpleGraph.Reachable.refl v
  have hpos : 1 ≤ cut_vertex_count (⊥ : SimpleGraph (Fin 1)) := by
    unfold cut_vertex_count
    apply Finset.card_pos.mpr
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hc
    obtain ⟨x, hx⟩ := hc.nonempty
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    exact hx (Subsingleton.elim x 0)
  have hmin : ∀ H : SimpleGraph (Fin 1), H.Connected →
      cut_vertex_count H = cut_vertex_count (⊥ : SimpleGraph (Fin 1)) →
      connected_vertex_subset_count (⊥ : SimpleGraph (Fin 1)) ≤ connected_vertex_subset_count H := by
    intro H _ _
    rw [show H = ⊥ from by
      ext a b
      fin_cases a; fin_cases b
      exact ⟨fun hh => H.irrefl hh, fun hh => hh.elim⟩]
  obtain ⟨P⟩ := h 1 (cut_vertex_count (⊥ : SimpleGraph (Fin 1))) ⊥ hpos hbot rfl hmin
  obtain ⟨a, l, ha, emb, bd⟩ := P
  have hcard : Fintype.card (CutRootTransfer1491.terminalPrefix a ha l).V = a + l := by
    have := (cut_rooted_bridge_prefix_structure a l ha).2.2
    simpa only [TerminalCore1491.along, CutRootTransfer1491.terminalPrefix] using this
  have hle := Fintype.card_le_of_injective (⇑emb) emb.injective
  rw [hcard, Fintype.card_fin] at hle
  omega
