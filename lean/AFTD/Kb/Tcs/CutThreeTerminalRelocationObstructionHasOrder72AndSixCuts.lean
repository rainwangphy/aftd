import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeTerminalBranchesForbidEveryRelocation
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.G

/-!
# cut_three_terminal_relocation_obstruction_has_order_72_and_six_cuts

Topic: graphs   Node: 5eeca2d1ac9d

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

For each of the three presentations of the relocation obstruction, the original graph is connected, has 72 vertices, and has exactly six cut vertices.
-/

section
namespace CoreCut1491
open CycleCut1491
theorem fullMask : decode 15 32767 = Finset.univ := by
  ext v; simp only [mem_decode,Finset.mem_univ,iff_true]
  have hv : ∀v : Fin 15, (32767:ℕ).testBit v.val=true := by decide +kernel
  exact hv v

theorem graph_good : graph.Connected ∧ cuts graph=∅ := by
  have hg := (is_connected 32767 (by decide)).2 (by decide +kernel)
  rw [fullMask,Finset.coe_univ] at hg
  refine ⟨(full_iff _).mp hg,?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hb : (32767:ℕ).testBit v.val=true := (mem_decode _ _).1 (by rw [fullMask]; exact Finset.mem_univ _)
  have hok : ∀v:Fin 15, marked (32767 ^^^ 2^v.val)=true := by decide +kernel
  have hc := (is_connected _ (Nat.xor_lt_two_pow (by decide : 32767 < 2^15) (one_lt v))).2 (hok v)
  dsimp only [one] at hc
  rw [del_decode _ _ hb,fullMask] at hc
  have hs : (((Finset.univ : Finset (Fin 15)).erase v):Set (Fin 15))={v}ᶜ := by ext; simp
  rw [hs] at hc
  exact ((mem_cuts _ _).1 hv) hc

theorem branch_good : branch.Connected ∧ (cuts branch).erase r = {Sum.inl (1:Fin 2)} := by
  have h2 := SimpleGraph.pathGraph_connected 1
  have h19 := (cycle_good 19 (by decide)).1
  have he : cuts Edge=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hset : ({u}ᶜ : Set (Fin 2)) = (({u.rev} : Finset (Fin 2)):Set (Fin 2)) := by
      ext v; fin_cases u <;> fin_cases v <;> decide
    exact (mem_cuts _ _ |>.1 hu) (by rw [hset]; exact singleton_conn Edge _)
  have hK : cuts branch = (insert (1:Fin 2) ((cuts Edge).erase 1)).map Function.Embedding.inl :=
    glued_cuts Edge C 1 0 h2 h19 ⟨0,by decide⟩ ⟨1,by decide⟩ (cycle_good 19 (by decide)).2
  rw [he] at hK
  refine ⟨join_conn Edge C 1 0 h2 h19,?_⟩
  rw [hK]
  simp only [Finset.erase_empty,Finset.insert_empty,Finset.map_singleton]
  change ({Sum.inl (1:Fin 2)} : Finset W).erase (Sum.inl 0) = _
  decide +kernel

theorem structural (s : Fin 3) :
    let G := graph_glue_at_root (remaining s) branch (vacant s) r
    G.Connected ∧ Fintype.card (Rem ⊕ Tip)=72 ∧ cut_vertex_count G=6 := by
  let j := left s
  let k := right s
  let i := source s
  have distinct : j≠k ∧ i≠j ∧ i≠k := by
    dsimp [i,j,k]; fin_cases s <;> decide
  have g := graph_good
  have b := branch_good
  have bn : ∃z:W, z≠r := ⟨Sum.inl 1,by decide⟩
  have headc := join_conn graph branch j r g.1 b.1
  have remc := join_conn (head s) branch (Sum.inl k) r headc b.1
  have ch := glue_cut_formula graph branch j r g.1 b.1 ⟨k,distinct.1.symm⟩ bn
  have cr := glue_cut_formula (head s) branch (Sum.inl k) r headc b.1
    ⟨Sum.inl j,fun h => distinct.1 (Sum.inl.inj h)⟩ bn
  have cg := glue_cut_formula (remaining s) branch (vacant s) r remc b.1
    ⟨Sum.inl (Sum.inl j),fun h => distinct.2.1 (Sum.inl.inj (Sum.inl.inj h)).symm⟩ bn
  have nk : Sum.inl k ∉ cuts (head s) := by rw [left_cut graph branch j k r distinct.1.symm b.1,g.2]; simp
  have ni : vacant s ∉ cuts (remaining s) := by
    rw [show vacant s = Sum.inl (Sum.inl i) by rfl,
      left_cut (head s) branch (Sum.inl k) (Sum.inl i) r (fun he => distinct.2.2 (Sum.inl.inj he)) b.1,
      left_cut graph branch j i r distinct.2.1 b.1,g.2]
    simp
  rw [g.2,b.2] at ch
  simp only [Finset.erase_empty,Finset.card_empty,Finset.card_singleton,zero_add] at ch
  rw [Finset.erase_eq_of_notMem nk,b.2,Finset.card_singleton] at cr
  change cut_vertex_count (remaining s)=cut_vertex_count (head s)+1+1 at cr
  change cut_vertex_count (head s)=2 at ch
  rw [ch] at cr
  rw [Finset.erase_eq_of_notMem ni,b.2,Finset.card_singleton] at cg
  change cut_vertex_count (graph_glue_at_root (remaining s) branch (vacant s) r)=cut_vertex_count (remaining s)+1+1 at cg
  rw [cr] at cg
  refine ⟨join_conn (remaining s) branch (vacant s) r remc b.1,?_,cg⟩
  decide +kernel
end CoreCut1491
end

theorem cut_three_terminal_relocation_obstruction_has_order_72_and_six_cuts (s : Fin 3) :
    let G := graph_glue_at_root (CoreCut1491.remaining s) CoreCut1491.branch (CoreCut1491.vacant s) CoreCut1491.r
    G.Connected ∧ Fintype.card (CoreCut1491.Rem ⊕ CoreCut1491.Tip)=72 ∧ cut_vertex_count G=6 := by exact CoreCut1491.structural s
