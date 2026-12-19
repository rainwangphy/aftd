import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorZeroProfile
import AFTD.Kb.Tcs.RootedExteriorZeroBound
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rooted_exterior_zero_domination

Topic: graphs   Node: 4dcd5bf0dd7e

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For any connected rooted graph of order a≥2 with no cut vertices away from the root, some proposed chain at parameters a,0 has both total and rooted counts no larger than those of the given graph.
-/

open CycleCut1491 CycleCut1491.Word in
theorem rooted_exterior_zero_domination (a : ℕ) (ha : 2 ≤ a) (S : CycleCut1491.Word.RootedGraph)
    (hc : S.graph.Connected) (hn : Fintype.card S.V = a) (hw : away S = 0) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain a 0 R ∧
      connected_vertex_subset_count R.graph ≤ connected_vertex_subset_count S.graph ∧
      connected_vertex_subset_count_through R.graph R.root ≤
        connected_vertex_subset_count_through S.graph S.root := by
  have counts (b : ℕ) (hb : 2 ≤ b) :
      let T := close (first 3 (by decide)) b hb
      (connected_vertex_subset_count T.graph : ℤ) = 6+2*x b-CycleCut1491.Word.delta b+3*x b ∧
        (connected_vertex_subset_count_through T.graph T.root : ℤ) = 4*(x b+1) := by
    dsimp only [close,first]
    obtain ⟨n,h⟩ := end_signature 3 (by decide)
    obtain ⟨m,j⟩ := end_signature b hb
    rw [graph_glue_connected_induced_count,graph_glue_rooted_count_product,Nat.cast_mul,n,m,h,j]
    norm_num [x,CycleCut1491.Word.delta]
    ring
  obtain ⟨hh,h|⟨rfl,h,h'⟩|⟨rfl,h,h'⟩⟩ := rooted_exterior_zero_profile a ha S hc hn hw
  · refine ⟨first a ha,Or.inl ⟨ha,rfl⟩,?_⟩
    have hs := first_sig a ha
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    dsimp only [signature,endpoint] at h1 h2
    dsimp only [first]
    constructor <;> omega
  · refine ⟨close (first 3 (by decide)) 2 (by decide),
      Or.inr (Or.inl ⟨2,by decide,by decide,by decide,rfl⟩),?_⟩
    have e := counts 2 (by decide)
    norm_num [x,CycleCut1491.Word.delta] at e
    exact ⟨(Nat.cast_le (α:=ℤ)).mp (e.1.le.trans h),(Nat.cast_le (α:=ℤ)).mp (e.2.le.trans h')⟩
  · refine ⟨close (first 3 (by decide)) 3 (by decide),
      Or.inr (Or.inl ⟨3,by decide,by decide,by decide,rfl⟩),?_⟩
    have e := counts 3 (by decide)
    norm_num [x,CycleCut1491.Word.delta] at e
    exact ⟨(Nat.cast_le (α:=ℤ)).mp (e.1.le.trans h),(Nat.cast_le (α:=ℤ)).mp (e.2.le.trans h')⟩
