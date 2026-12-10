import AFTD.Prelude
import AFTD.Kb.Tcs.CutTerminalCompressionShapeFromOutwardFiberIsomorphisms
import AFTD.Kb.Tcs.CutBranchingBlockHasSimpleOuterBranchesForAnyAnchor
import AFTD.Kb.Tcs.CutIntrinsicFiberIsomorphicTerminalPrefix
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutAntipodalBlockPath

/-!
# cut_multiroot_block_terminal_compression_shape_of_terminal_outward_fibers

Topic: graphs   Node: 1f80a63a09a5

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4. Conditional assembly of the terminal compression shape from the shape of the outward fibers.

Let G be a connected graph on n labelled vertices containing a vertex set S with at least three cut vertices of G whose induced graph is connected and stays connected after deleting any one vertex of S. Assume the following for every maximal such block B with at least three cut vertices of G, every labelling f of the vertices by elements of B (fixing B, with connected fibers, with every edge between different fibers lying inside B, and with a vertex of B a cut vertex exactly when its fiber has another vertex) and every anchor vertex s such that each other maximal block meeting a fiber different from the fiber of s has at most two cut vertices of G: for every cut vertex u of B other than the label of s, the fiber of u is isomorphic to a terminal prefix (an end gadget of some order a at least 2 followed by l bridges) with the root of the prefix sent to u. Then G is isomorphic to a two-connected core B on k vertices with a valid rooted exterior A glued at a core vertex u (bridge path of length 0) and a list of at least two terminal branches at distinct core vertices different from u, with k at least the number of branches plus one, and with the rooted connected-set count of A at least one plus the binomial coefficient (size choose 2) of every branch.
-/

theorem cut_multiroot_block_terminal_compression_shape_of_terminal_outward_fibers (n : ℕ) (G : SimpleGraph (Fin n)) (hg : G.Connected)
    (hblock : ∃ S : Finset (Fin n), 3 ≤ (S ∩ CycleCut1491.cuts G).card ∧ (G.induce (S : Set (Fin n))).Connected ∧
      ∀ v ∈ S, (G.induce (↑(S.erase v) : Set (Fin n))).Connected)
    (harms : ∀ (B : Finset (Fin n)) (f : Fin n → Fin n) (s : Fin n), CutPeripheral1491.Heavy G B →
      (∀ x, f x ∈ B) → (∀ u ∈ B, f u = u) → (∀ u ∈ B, (G.induce {x | f x = u}).Connected) →
      (∀ x y, G.Adj x y → f x ≠ f y → x ∈ B ∧ y ∈ B) →
      (∀ u ∈ B, u ∈ CycleCut1491.cuts G ↔ ∃ x, x ≠ u ∧ f x = u) →
      (∀ C : Finset (Fin n), CutPeripheral1491.MaxBlock G C → C ≠ B → (∃ x ∈ C, f x ≠ f s) →
        (C ∩ CycleCut1491.cuts G).card ≤ 2) →
      ∀ u ∈ B, u ∈ CycleCut1491.cuts G → u ≠ f s →
        ∃ (a l : ℕ) (ha : 2 ≤ a) (e : (CutRootTransfer1491.terminalPrefix a ha l).graph ≃g (G.induce {x | f x = u})),
          (e (CutRootTransfer1491.terminalPrefix a ha l).root).val = u) :
    ∃ (k : ℕ) (B : SimpleGraph (Fin k)) (u : Fin k) (ps : List (TerminalCore1491.Branch k))
      (A : CycleCut1491.Word.RootedGraph),
      B.Connected ∧ (∀ v : Fin k, (B.induce ({v}ᶜ : Set (Fin k))).Connected) ∧
      CycleCut1491.Word.valid A ∧ 2 ≤ ps.length ∧ ps.length+1 ≤ k ∧
      (ps.map TerminalCore1491.Branch.site).Nodup ∧ u ∉ ps.map TerminalCore1491.Branch.site ∧
      (∀ p ∈ ps, p.size.choose 2+1 ≤ connected_vertex_subset_count_through A.graph A.root) ∧
      Nonempty (G ≃g (cut_multiroot_core_with_terminal_paths B u ps A 0).graph) := by
  classical
  obtain ⟨S, hS3, hSc, hSd⟩ := hblock
  have hS2 : 2 ≤ S.card := le_trans (by omega) (le_trans hS3 (Finset.card_le_card Finset.inter_subset_left))
  have hs : ∃ S : Finset (Fin n), CutPeripheral1491.Nonseparable G S ∧ 3 ≤ (S ∩ CycleCut1491.cuts G).card :=
    ⟨S, ⟨hS2, hSc, hSd⟩, hS3⟩
  obtain ⟨s0, -⟩ : ∃ x, x ∈ S := Finset.card_pos.mp (by omega)
  -- first pass: any anchor, to find one pendant terminal prefix
  obtain ⟨B0, f0, hH0, hm0, hf0, hc0, hx0, hcut0, hout0⟩ :=
    cut_branching_block_has_simple_outer_branches_for_any_anchor G hg s0 hs
  have hP : Nonempty (CutRootTransfer1491.Pendant G) := by
    have h3 := hH0.2
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ B0 ∩ CycleCut1491.cuts G, u ≠ f0 s0 := by
      by_contra hcon
      push Not at hcon
      have : B0 ∩ CycleCut1491.cuts G ⊆ {f0 s0} := fun u hu => Finset.mem_singleton.mpr (hcon u hu)
      have := Finset.card_le_card this
      simp at this
      omega
    rw [Finset.mem_inter] at hu
    obtain ⟨a, l, ha, e, he⟩ := harms B0 f0 s0 hH0 hm0 hf0 hc0 hx0 hcut0 hout0 u hu.1 hu.2 hne
    obtain ⟨P, -⟩ := cut_intrinsic_fiber_isomorphic_terminal_prefix B0 f0 hf0 hx0 u hu.1 a l ha e he
    exact ⟨P⟩
  obtain ⟨P, hmax, -⟩ :=
    cut_maximum_terminal_prefix_dominates_inward_fiber_of_every_branching_block G hg hP
  -- second pass: anchor at the root of a maximum pendant prefix
  obtain ⟨B, f, hH, hm, hf, hc, hx, hcut, hout⟩ :=
    cut_branching_block_has_simple_outer_branches_for_any_anchor G hg
      (P.embedding (CutRootTransfer1491.terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root) hs
  exact cut_terminal_compression_shape_from_outward_fiber_isomorphisms G hg P hmax B f hH.2
    hH.1.1.2.1 hH.1.1.2.2 hm hf hc hx hcut
    (fun u hu hucut hne => harms B f _ hH hm hf hc hx hcut hout u hu hucut hne)
