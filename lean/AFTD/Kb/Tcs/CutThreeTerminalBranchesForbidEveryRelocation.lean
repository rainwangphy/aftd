import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeEarCoreTwoRootCounts
import AFTD.Kb.Tcs.CycleGraphConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CycleGraphRootedConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutEndGadgetConnectedCount
import AFTD.Kb.Tcs.PathGraphEndpointPairConnectedCount
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCountAny
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.GraphRootRehangConnectedSetDifference
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.InstDecidableRelPathGraph
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.PathGraphEndpointConnectedVertexSubsetCount
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# cut_three_terminal_branches_forbid_every_relocation

Topic: graphs   Node: aa803fe8ff4c

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

Attach a 19-cycle by one bridge to each of the three ear midpoints. For every choice of branch to detach and every other attachment vertex in the remaining graph, the relocated graph has strictly more connected induced sets.
-/

section
namespace CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
theorem tally_25 : tally 25 0 15=608 := by rw [tally_packed]; decide +kernel
theorem tally_26 : tally 26 0 15=624 := by rw [tally_packed]; decide +kernel
theorem tally_28 : tally 28 0 15=608 := by rw [tally_packed]; decide +kernel
theorem tally_41 : tally 41 0 15=624 := by rw [tally_packed]; decide +kernel
theorem tally_42 : tally 42 0 15=608 := by rw [tally_packed]; decide +kernel
theorem tally_44 : tally 44 0 15=608 := by rw [tally_packed]; decide +kernel
theorem tally_49 : tally 49 0 15=608 := by rw [tally_packed]; decide +kernel
theorem tally_50 : tally 50 0 15=608 := by rw [tally_packed]; decide +kernel
theorem tally_52 : tally 52 0 15=624 := by rw [tally_packed]; decide +kernel
theorem tally_56 : tally 56 0 15=352 := by rw [tally_packed]; decide +kernel
theorem tally_88 : tally 88 0 15=448 := by rw [tally_packed]; decide +kernel
theorem tally_104 : tally 104 0 15=448 := by rw [tally_packed]; decide +kernel
theorem tally_112 : tally 112 0 15=464 := by rw [tally_packed]; decide +kernel
theorem tally_152 : tally 152 0 15=448 := by rw [tally_packed]; decide +kernel
theorem tally_168 : tally 168 0 15=464 := by rw [tally_packed]; decide +kernel
theorem tally_176 : tally 176 0 15=448 := by rw [tally_packed]; decide +kernel
theorem tally_280 : tally 280 0 15=464 := by rw [tally_packed]; decide +kernel
theorem tally_296 : tally 296 0 15=448 := by rw [tally_packed]; decide +kernel
theorem tally_304 : tally 304 0 15=448 := by rw [tally_packed]; decide +kernel
theorem tally_536 : tally 536 0 15=544 := by rw [tally_packed]; decide +kernel
theorem tally_552 : tally 552 0 15=552 := by rw [tally_packed]; decide +kernel
theorem tally_560 : tally 560 0 15=416 := by rw [tally_packed]; decide +kernel
theorem tally_1048 : tally 1048 0 15=552 := by rw [tally_packed]; decide +kernel
theorem tally_1064 : tally 1064 0 15=544 := by rw [tally_packed]; decide +kernel
theorem tally_1072 : tally 1072 0 15=416 := by rw [tally_packed]; decide +kernel
theorem tally_2072 : tally 2072 0 15=552 := by rw [tally_packed]; decide +kernel
theorem tally_2088 : tally 2088 0 15=416 := by rw [tally_packed]; decide +kernel
theorem tally_2096 : tally 2096 0 15=544 := by rw [tally_packed]; decide +kernel
theorem tally_4120 : tally 4120 0 15=544 := by rw [tally_packed]; decide +kernel
theorem tally_4136 : tally 4136 0 15=416 := by rw [tally_packed]; decide +kernel
theorem tally_4144 : tally 4144 0 15=552 := by rw [tally_packed]; decide +kernel
theorem tally_8216 : tally 8216 0 15=416 := by rw [tally_packed]; decide +kernel
theorem tally_8232 : tally 8232 0 15=544 := by rw [tally_packed]; decide +kernel
theorem tally_8240 : tally 8240 0 15=552 := by rw [tally_packed]; decide +kernel
theorem tally_16408 : tally 16408 0 15=416 := by rw [tally_packed]; decide +kernel
theorem tally_16424 : tally 16424 0 15=552 := by rw [tally_packed]; decide +kernel
theorem tally_16432 : tally 16432 0 15=544 := by rw [tally_packed]; decide +kernel
end CoreCut1491
end

section
namespace CoreCut1491
abbrev Edge := SimpleGraph.pathGraph 2
abbrev C := SimpleGraph.cycleGraph 19
abbrev W := Fin 2 ⊕ {t : Fin 19 // t≠0}
abbrev branch : SimpleGraph W := graph_glue_at_root Edge C (1 : Fin 2) (0 : Fin 19)
abbrev r : W := Sum.inl 0

theorem edge_roots : connected_vertex_subset_count_through Edge 0=2 ∧
    connected_vertex_subset_count_through Edge 1=2 ∧
    connected_vertex_subset_count_through_two Edge 0 1=1 := by
  exact ⟨path_graph_endpoint_connected_vertex_subset_count 2 (by decide),
    CycleCut1491.path_last 1,path_graph_endpoint_pair_connected_count 1⟩

theorem cycle_root (z : Fin 19) : connected_vertex_subset_count_through C z=172 := by
  exact CycleCut1491.rooted 19 (by decide) z

theorem cycle_pair_low (z : Fin 19) (hz : z≠0) :
    82 ≤ connected_vertex_subset_count_through_two C 0 z := by
  have hp : 0 < z.val := by
    by_contra! h
    exact hz (Fin.ext (by change z.val=0; omega))
  have hh := CycleCut1491.two 19 (by decide) z hp
  change connected_vertex_subset_count_through_two C 0 z=_ at hh
  rw [hh]
  fin_cases z <;> decide

theorem pair_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    connected_vertex_subset_count_through_two G u v = connected_vertex_subset_count_through_two G v u := by
  classical
  unfold connected_vertex_subset_count_through_two
  apply congrArg Finset.card
  ext S
  simp [and_comm,and_left_comm,and_assoc]

theorem branch_weight : connected_vertex_subset_count_through branch r=173 := by
  have h := graph_glue_rooted_count Edge C 1 0 0
  rw [edge_roots.1,edge_roots.2.2,cycle_root] at h
  change (connected_vertex_subset_count_through branch r:ℤ)=_ at h
  omega

theorem branch_target (z : W) (hz : z≠r) :
    82 ≤ connected_vertex_subset_count_through_two branch r z ∧
    connected_vertex_subset_count_through branch z=172+connected_vertex_subset_count_through_two branch r z := by
  cases z with
  | inl v =>
    have hv : v=1 := by fin_cases v <;> simp_all [r]
    subst v
    have hR := graph_glue_rooted_count_product Edge C 1 0
    rw [edge_roots.2.1,cycle_root] at hR
    have hpair : connected_vertex_subset_count_through_two branch r (Sum.inl 1) = 172 := by
      have h := CoreCut1491.Project.weighted_fam Edge C 1 (0:Fin 19)
        (fun S => (0:Fin 2)∈S ∧ 1∈S) (fun S h => ⟨0,h.1⟩)
      have hB : (Project.fam Edge (fun S => (0:Fin 2)∈S ∧ 1∈S)).card = 1 := by
        apply Eq.trans _ edge_roots.2.2
        unfold Project.fam connected_vertex_subset_count_through_two
        congr 1; ext S; simp [and_assoc]
      have hC : (Project.fam Edge (fun S => ((0:Fin 2)∈S ∧ 1∈S) ∧ 1∈S)).card=1 := by
        apply Eq.trans _ hB
        apply congrArg Finset.card
        ext S
        simp [Project.fam,and_assoc]
      have hA : (Project.fam branch (fun S => (0:Fin 2)∈Project.glue_left_finset (0:Fin 19) S ∧
          1∈Project.glue_left_finset (0:Fin 19) S)).card =
          connected_vertex_subset_count_through_two branch r (Sum.inl 1) := by
        unfold Project.fam connected_vertex_subset_count_through_two
        congr 1; ext S; simp [r,and_assoc]
      rw [hA,hB,hC,cycle_root] at h
      omega
    change 82 ≤ connected_vertex_subset_count_through_two branch r (Sum.inl 1) ∧
        connected_vertex_subset_count_through branch (Sum.inl 1)=_
    rw [hpair]
    exact ⟨by decide,by simpa [branch] using hR⟩
  | inr z =>
    have hp := graph_glue_rooted_pair_count Edge C 1 0 0 z.val z.property
    rw [edge_roots.2.2,one_mul] at hp
    have ht := graph_glue_right_rooted_count_any Edge C 1 0 z.val
    rw [edge_roots.2.1,cycle_root] at ht
    simp only [graph_glue_right_vertex,dif_neg z.property] at ht
    have hmin := cycle_pair_low z.val z.property
    change 82 ≤ connected_vertex_subset_count_through_two branch r (Sum.inr z) ∧ _
    rw [hp]
    change (connected_vertex_subset_count_through branch (Sum.inr z):ℤ)=_ at ht
    exact ⟨hmin,by omega⟩

def source (s : Fin 3) : Fin 15 := ![3,4,5] s
def left (s : Fin 3) : Fin 15 := ![4,3,3] s
def right (s : Fin 3) : Fin 15 := ![5,5,4] s

abbrev Tip := {t : W // t≠r}
abbrev Head := Fin 15 ⊕ Tip
abbrev Rem := Head ⊕ Tip

abbrev head (s : Fin 3) := graph_glue_at_root graph branch (left s) r
abbrev remaining (s : Fin 3) := graph_glue_at_root (head s) branch (Sum.inl (right s)) r
abbrev vacant (s : Fin 3) : Rem := Sum.inl (Sum.inl (source s))

theorem tail_target {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (x : V) (z : Tip) :
    (connected_vertex_subset_count_through (graph_glue_at_root H branch x r) (Sum.inr z) : ℤ) =
      172 + (connected_vertex_subset_count_through_two branch r z.val : ℤ) *
        (connected_vertex_subset_count_through H x : ℤ) := by
  have ht := graph_glue_right_rooted_count_any H branch x r z.val
  simp only [graph_glue_right_vertex,dif_neg z.property] at ht
  rw [(branch_target z.val z.property).2] at ht
  push_cast at ht
  linarith only [ht]

theorem first_target (s : Fin 3) (z : Tip) :
    (connected_vertex_subset_count_through (remaining s) (Sum.inl (Sum.inr z)) : ℤ) =
      172+(connected_vertex_subset_count_through_two branch r z.val : ℤ)*beforeValue (left s) (right s) := by
  have ht := graph_glue_rooted_count (head s) branch (Sum.inl (right s)) (Sum.inr z) r
  rw [tail_target,branch_weight,pair_symm _ (Sum.inr z)] at ht
  rw [graph_glue_rooted_pair_count graph branch (left s) (right s) r z.val z.property,
    pair_symm graph (right s),pair_value,single_value] at ht
  push_cast at ht
  rw [ht]
  unfold beforeValue
  ring

theorem second_target (s : Fin 3) (z : Tip) :
    (connected_vertex_subset_count_through (remaining s) (Sum.inr z) : ℤ) =
      172+(connected_vertex_subset_count_through_two branch r z.val : ℤ)*beforeValue (right s) (left s) := by
  rw [tail_target,left_root_after branch r branch_weight]
end CoreCut1491
end

section
namespace CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
def values (s : Fin 3) (u : Fin 15) : ℤ := ![![18435648,18435648,18914496,10673860,22654004,22654004,14073121,13592897,13592897,12614307,12614307,16448187,16687611,16687611,16448187],![18914496,18435648,18435648,22654004,10673860,22654004,13592897,14073121,13592897,16687611,16448187,12614307,12614307,16448187,16687611],![18435648,18914496,18435648,22654004,22654004,10673860,13592897,13592897,14073121,16448187,16687611,16687611,16448187,12614307,12614307]] s u
theorem values_ok (s : Fin 3) (u : Fin 15) : coreRootValue u (left s) (right s)=values s u := by
  fin_cases s <;> fin_cases u
  · change (tally 1 0 15 : ℤ) + 172*(tally 17 0 15 : ℤ) + 172*(tally 33 0 15 : ℤ) + 172^2*(tally 49 0 15 : ℤ) = 18435648
    norm_num only [tally_1,tally_17,tally_33,tally_49]
  · change (tally 2 0 15 : ℤ) + 172*(tally 18 0 15 : ℤ) + 172*(tally 34 0 15 : ℤ) + 172^2*(tally 50 0 15 : ℤ) = 18435648
    norm_num only [tally_2,tally_18,tally_34,tally_50]
  · change (tally 4 0 15 : ℤ) + 172*(tally 20 0 15 : ℤ) + 172*(tally 36 0 15 : ℤ) + 172^2*(tally 52 0 15 : ℤ) = 18914496
    norm_num only [tally_4,tally_20,tally_36,tally_52]
  · change (tally 8 0 15 : ℤ) + 172*(tally 24 0 15 : ℤ) + 172*(tally 40 0 15 : ℤ) + 172^2*(tally 56 0 15 : ℤ) = 10673860
    norm_num only [tally_8,tally_24,tally_40,tally_56]
  · change (tally 16 0 15 : ℤ) + 172*(tally 16 0 15 : ℤ) + 172*(tally 48 0 15 : ℤ) + 172^2*(tally 48 0 15 : ℤ) = 22654004
    norm_num only [tally_16,tally_48]
  · change (tally 32 0 15 : ℤ) + 172*(tally 48 0 15 : ℤ) + 172*(tally 32 0 15 : ℤ) + 172^2*(tally 48 0 15 : ℤ) = 22654004
    norm_num only [tally_32,tally_48]
  · change (tally 64 0 15 : ℤ) + 172*(tally 80 0 15 : ℤ) + 172*(tally 96 0 15 : ℤ) + 172^2*(tally 112 0 15 : ℤ) = 14073121
    norm_num only [tally_64,tally_80,tally_96,tally_112]
  · change (tally 128 0 15 : ℤ) + 172*(tally 144 0 15 : ℤ) + 172*(tally 160 0 15 : ℤ) + 172^2*(tally 176 0 15 : ℤ) = 13592897
    norm_num only [tally_128,tally_144,tally_160,tally_176]
  · change (tally 256 0 15 : ℤ) + 172*(tally 272 0 15 : ℤ) + 172*(tally 288 0 15 : ℤ) + 172^2*(tally 304 0 15 : ℤ) = 13592897
    norm_num only [tally_256,tally_272,tally_288,tally_304]
  · change (tally 512 0 15 : ℤ) + 172*(tally 528 0 15 : ℤ) + 172*(tally 544 0 15 : ℤ) + 172^2*(tally 560 0 15 : ℤ) = 12614307
    norm_num only [tally_512,tally_528,tally_544,tally_560]
  · change (tally 1024 0 15 : ℤ) + 172*(tally 1040 0 15 : ℤ) + 172*(tally 1056 0 15 : ℤ) + 172^2*(tally 1072 0 15 : ℤ) = 12614307
    norm_num only [tally_1024,tally_1040,tally_1056,tally_1072]
  · change (tally 2048 0 15 : ℤ) + 172*(tally 2064 0 15 : ℤ) + 172*(tally 2080 0 15 : ℤ) + 172^2*(tally 2096 0 15 : ℤ) = 16448187
    norm_num only [tally_2048,tally_2064,tally_2080,tally_2096]
  · change (tally 4096 0 15 : ℤ) + 172*(tally 4112 0 15 : ℤ) + 172*(tally 4128 0 15 : ℤ) + 172^2*(tally 4144 0 15 : ℤ) = 16687611
    norm_num only [tally_4096,tally_4112,tally_4128,tally_4144]
  · change (tally 8192 0 15 : ℤ) + 172*(tally 8208 0 15 : ℤ) + 172*(tally 8224 0 15 : ℤ) + 172^2*(tally 8240 0 15 : ℤ) = 16687611
    norm_num only [tally_8192,tally_8208,tally_8224,tally_8240]
  · change (tally 16384 0 15 : ℤ) + 172*(tally 16400 0 15 : ℤ) + 172*(tally 16416 0 15 : ℤ) + 172^2*(tally 16432 0 15 : ℤ) = 16448187
    norm_num only [tally_16384,tally_16400,tally_16416,tally_16432]
  · change (tally 1 0 15 : ℤ) + 172*(tally 9 0 15 : ℤ) + 172*(tally 33 0 15 : ℤ) + 172^2*(tally 41 0 15 : ℤ) = 18914496
    norm_num only [tally_1,tally_9,tally_33,tally_41]
  · change (tally 2 0 15 : ℤ) + 172*(tally 10 0 15 : ℤ) + 172*(tally 34 0 15 : ℤ) + 172^2*(tally 42 0 15 : ℤ) = 18435648
    norm_num only [tally_2,tally_10,tally_34,tally_42]
  · change (tally 4 0 15 : ℤ) + 172*(tally 12 0 15 : ℤ) + 172*(tally 36 0 15 : ℤ) + 172^2*(tally 44 0 15 : ℤ) = 18435648
    norm_num only [tally_4,tally_12,tally_36,tally_44]
  · change (tally 8 0 15 : ℤ) + 172*(tally 8 0 15 : ℤ) + 172*(tally 40 0 15 : ℤ) + 172^2*(tally 40 0 15 : ℤ) = 22654004
    norm_num only [tally_8,tally_40]
  · change (tally 16 0 15 : ℤ) + 172*(tally 24 0 15 : ℤ) + 172*(tally 48 0 15 : ℤ) + 172^2*(tally 56 0 15 : ℤ) = 10673860
    norm_num only [tally_16,tally_24,tally_48,tally_56]
  · change (tally 32 0 15 : ℤ) + 172*(tally 40 0 15 : ℤ) + 172*(tally 32 0 15 : ℤ) + 172^2*(tally 40 0 15 : ℤ) = 22654004
    norm_num only [tally_32,tally_40]
  · change (tally 64 0 15 : ℤ) + 172*(tally 72 0 15 : ℤ) + 172*(tally 96 0 15 : ℤ) + 172^2*(tally 104 0 15 : ℤ) = 13592897
    norm_num only [tally_64,tally_72,tally_96,tally_104]
  · change (tally 128 0 15 : ℤ) + 172*(tally 136 0 15 : ℤ) + 172*(tally 160 0 15 : ℤ) + 172^2*(tally 168 0 15 : ℤ) = 14073121
    norm_num only [tally_128,tally_136,tally_160,tally_168]
  · change (tally 256 0 15 : ℤ) + 172*(tally 264 0 15 : ℤ) + 172*(tally 288 0 15 : ℤ) + 172^2*(tally 296 0 15 : ℤ) = 13592897
    norm_num only [tally_256,tally_264,tally_288,tally_296]
  · change (tally 512 0 15 : ℤ) + 172*(tally 520 0 15 : ℤ) + 172*(tally 544 0 15 : ℤ) + 172^2*(tally 552 0 15 : ℤ) = 16687611
    norm_num only [tally_512,tally_520,tally_544,tally_552]
  · change (tally 1024 0 15 : ℤ) + 172*(tally 1032 0 15 : ℤ) + 172*(tally 1056 0 15 : ℤ) + 172^2*(tally 1064 0 15 : ℤ) = 16448187
    norm_num only [tally_1024,tally_1032,tally_1056,tally_1064]
  · change (tally 2048 0 15 : ℤ) + 172*(tally 2056 0 15 : ℤ) + 172*(tally 2080 0 15 : ℤ) + 172^2*(tally 2088 0 15 : ℤ) = 12614307
    norm_num only [tally_2048,tally_2056,tally_2080,tally_2088]
  · change (tally 4096 0 15 : ℤ) + 172*(tally 4104 0 15 : ℤ) + 172*(tally 4128 0 15 : ℤ) + 172^2*(tally 4136 0 15 : ℤ) = 12614307
    norm_num only [tally_4096,tally_4104,tally_4128,tally_4136]
  · change (tally 8192 0 15 : ℤ) + 172*(tally 8200 0 15 : ℤ) + 172*(tally 8224 0 15 : ℤ) + 172^2*(tally 8232 0 15 : ℤ) = 16448187
    norm_num only [tally_8192,tally_8200,tally_8224,tally_8232]
  · change (tally 16384 0 15 : ℤ) + 172*(tally 16392 0 15 : ℤ) + 172*(tally 16416 0 15 : ℤ) + 172^2*(tally 16424 0 15 : ℤ) = 16687611
    norm_num only [tally_16384,tally_16392,tally_16416,tally_16424]
  · change (tally 1 0 15 : ℤ) + 172*(tally 9 0 15 : ℤ) + 172*(tally 17 0 15 : ℤ) + 172^2*(tally 25 0 15 : ℤ) = 18435648
    norm_num only [tally_1,tally_9,tally_17,tally_25]
  · change (tally 2 0 15 : ℤ) + 172*(tally 10 0 15 : ℤ) + 172*(tally 18 0 15 : ℤ) + 172^2*(tally 26 0 15 : ℤ) = 18914496
    norm_num only [tally_2,tally_10,tally_18,tally_26]
  · change (tally 4 0 15 : ℤ) + 172*(tally 12 0 15 : ℤ) + 172*(tally 20 0 15 : ℤ) + 172^2*(tally 28 0 15 : ℤ) = 18435648
    norm_num only [tally_4,tally_12,tally_20,tally_28]
  · change (tally 8 0 15 : ℤ) + 172*(tally 8 0 15 : ℤ) + 172*(tally 24 0 15 : ℤ) + 172^2*(tally 24 0 15 : ℤ) = 22654004
    norm_num only [tally_8,tally_24]
  · change (tally 16 0 15 : ℤ) + 172*(tally 24 0 15 : ℤ) + 172*(tally 16 0 15 : ℤ) + 172^2*(tally 24 0 15 : ℤ) = 22654004
    norm_num only [tally_16,tally_24]
  · change (tally 32 0 15 : ℤ) + 172*(tally 40 0 15 : ℤ) + 172*(tally 48 0 15 : ℤ) + 172^2*(tally 56 0 15 : ℤ) = 10673860
    norm_num only [tally_32,tally_40,tally_48,tally_56]
  · change (tally 64 0 15 : ℤ) + 172*(tally 72 0 15 : ℤ) + 172*(tally 80 0 15 : ℤ) + 172^2*(tally 88 0 15 : ℤ) = 13592897
    norm_num only [tally_64,tally_72,tally_80,tally_88]
  · change (tally 128 0 15 : ℤ) + 172*(tally 136 0 15 : ℤ) + 172*(tally 144 0 15 : ℤ) + 172^2*(tally 152 0 15 : ℤ) = 13592897
    norm_num only [tally_128,tally_136,tally_144,tally_152]
  · change (tally 256 0 15 : ℤ) + 172*(tally 264 0 15 : ℤ) + 172*(tally 272 0 15 : ℤ) + 172^2*(tally 280 0 15 : ℤ) = 14073121
    norm_num only [tally_256,tally_264,tally_272,tally_280]
  · change (tally 512 0 15 : ℤ) + 172*(tally 520 0 15 : ℤ) + 172*(tally 528 0 15 : ℤ) + 172^2*(tally 536 0 15 : ℤ) = 16448187
    norm_num only [tally_512,tally_520,tally_528,tally_536]
  · change (tally 1024 0 15 : ℤ) + 172*(tally 1032 0 15 : ℤ) + 172*(tally 1040 0 15 : ℤ) + 172^2*(tally 1048 0 15 : ℤ) = 16687611
    norm_num only [tally_1024,tally_1032,tally_1040,tally_1048]
  · change (tally 2048 0 15 : ℤ) + 172*(tally 2056 0 15 : ℤ) + 172*(tally 2064 0 15 : ℤ) + 172^2*(tally 2072 0 15 : ℤ) = 16687611
    norm_num only [tally_2048,tally_2056,tally_2064,tally_2072]
  · change (tally 4096 0 15 : ℤ) + 172*(tally 4104 0 15 : ℤ) + 172*(tally 4112 0 15 : ℤ) + 172^2*(tally 4120 0 15 : ℤ) = 16448187
    norm_num only [tally_4096,tally_4104,tally_4112,tally_4120]
  · change (tally 8192 0 15 : ℤ) + 172*(tally 8200 0 15 : ℤ) + 172*(tally 8208 0 15 : ℤ) + 172^2*(tally 8216 0 15 : ℤ) = 12614307
    norm_num only [tally_8192,tally_8200,tally_8208,tally_8216]
  · change (tally 16384 0 15 : ℤ) + 172*(tally 16392 0 15 : ℤ) + 172*(tally 16400 0 15 : ℤ) + 172^2*(tally 16408 0 15 : ℤ) = 12614307
    norm_num only [tally_16384,tally_16392,tally_16400,tally_16408]
theorem weight_before (s : Fin 3) : beforeValue (left s) (right s)=130948 ∧ beforeValue (right s) (left s)=130948 := by
  fin_cases s <;> constructor
  · change (tally 16 0 15 : ℤ)+172*(tally 48 0 15 : ℤ)=130948
    norm_num only [tally_16,tally_48]
  · change (tally 32 0 15 : ℤ)+172*(tally 48 0 15 : ℤ)=130948
    norm_num only [tally_32,tally_48]
  · change (tally 8 0 15 : ℤ)+172*(tally 40 0 15 : ℤ)=130948
    norm_num only [tally_8,tally_40]
  · change (tally 32 0 15 : ℤ)+172*(tally 40 0 15 : ℤ)=130948
    norm_num only [tally_32,tally_40]
  · change (tally 8 0 15 : ℤ)+172*(tally 24 0 15 : ℤ)=130948
    norm_num only [tally_8,tally_24]
  · change (tally 16 0 15 : ℤ)+172*(tally 24 0 15 : ℤ)=130948
    norm_num only [tally_16,tally_24]
theorem unique_minimum (s : Fin 3) (z : Rem) (hz : z ≠ vacant s) :
    connected_vertex_subset_count_through (remaining s) (vacant s) <
      connected_vertex_subset_count_through (remaining s) z := by
  have hsrc := core_root_after branch r branch_weight (source s) (left s) (right s)
  rw [values_ok] at hsrc
  have hval : ∀ i : Fin 3, values i (source i)=10673860 := by decide +kernel
  rw [hval] at hsrc
  rcases z with (u|u)|u
  · have hu : u ≠ source s := by intro he; exact hz (by rw [he])
    have touch := core_root_after branch r branch_weight u (left s) (right s)
    rw [values_ok] at touch
    have hcomp : ∀ i : Fin 3, ∀v : Fin 15, v≠source i → 10673860 < values i v := by decide +kernel
    exact_mod_cast (hsrc.trans_lt ((hcomp s u hu).trans_eq touch.symm))
  · have ht := first_target s u
    rw [(weight_before s).1] at ht
    have hl := (branch_target u.val u.property).1
    change connected_vertex_subset_count_through (remaining s) (vacant s) < _
    change (connected_vertex_subset_count_through (remaining s) (vacant s) : ℤ)=_ at hsrc
    omega
  · have ht := second_target s u
    rw [(weight_before s).2] at ht
    have hl := (branch_target u.val u.property).1
    change (connected_vertex_subset_count_through (remaining s) (vacant s) : ℤ)=_ at hsrc
    omega
theorem every_relocation_increases (s : Fin 3) (z : Rem) (hz : z≠vacant s) :
    connected_vertex_subset_count (graph_glue_at_root (remaining s) branch (vacant s) r) <
      connected_vertex_subset_count (graph_glue_at_root (remaining s) branch z r) := by
  have h := graph_root_rehang_connected_set_difference (remaining s) branch (vacant s) z r
  rw [branch_weight] at h
  have hlt := unique_minimum s z hz
  omega
end CoreCut1491
end

theorem cut_three_terminal_branches_forbid_every_relocation (s : Fin 3) (z : CoreCut1491.Rem) (hz : z≠CoreCut1491.vacant s) :
    connected_vertex_subset_count (graph_glue_at_root (CoreCut1491.remaining s) CoreCut1491.branch (CoreCut1491.vacant s) CoreCut1491.r) <
      connected_vertex_subset_count (graph_glue_at_root (CoreCut1491.remaining s) CoreCut1491.branch z CoreCut1491.r) := by exact CoreCut1491.every_relocation_increases s z hz
