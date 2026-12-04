import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeEarConnectedMaskCertificate
import AFTD.Kb.Tcs.GraphGlueMarkedFamilyCount
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot

/-!
# cut_three_ear_core_single_root_counts

Topic: graphs   Node: f4f29b293d36

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

The lettered vertices, ear midpoints, and nine subdivision vertices have the displayed exact one-root connected-set counts.
-/

section
namespace CoreCut1491
open Project
def one (v : Fin 15) : ℕ := 2^v.val
def two (u v : Fin 15) : ℕ := one u ||| one v
def three (u v w : Fin 15) : ℕ := two u v ||| one w

theorem one_lt (u : Fin 15) : one u < 2^15 := Nat.pow_lt_pow_right (by decide) u.isLt
theorem two_lt (u v : Fin 15) : two u v < 2^15 := Nat.or_lt_two_pow (one_lt _) (one_lt _)
theorem three_lt (u v w : Fin 15) : three u v w < 2^15 := Nat.or_lt_two_pow (two_lt _ _) (one_lt _)

theorem required_iff (r m : ℕ) (hr : r < 2^15) :
    decode 15 r ⊆ decode 15 m ↔ required r m=true := by
  simp only [required,beq_iff_eq,Nat.eq_iff_testBit_eq,Nat.testBit_and]
  constructor
  · intro h i
    by_cases hi : i < 15
    · by_cases hb : r.testBit i
      · have hh := (mem_decode (⟨i,hi⟩ : Fin 15) _).1 (h ((mem_decode _ _).2 hb))
        simp [hb,hh]
      · simp [Bool.eq_false_iff.mpr hb]
    · have hp : 2^15 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_eq_false_of_lt (hr.trans_le hp)]
  · intro h v hv
    have hh := h v.val
    have hb := (mem_decode v r).1 hv
    apply (mem_decode v m).2
    simpa [hb] using hh

theorem fam_value (r : ℕ) (hr : r < 2^15) :
    (fam graph (fun S => decode 15 r ⊆ S)).card = tally r 0 15 := by
  classical
  rw [tally_eq]
  let P := fun S : Finset (Fin 15) => decode 15 r ⊆ S
  have h := count_masks 15 graph marked is_connected P (required r) (fun m _ => required_iff r m hr)
  convert h using 1
  apply congrArg Finset.card
  ext S
  simp [P,fam]

theorem single_value (v : Fin 15) :
    connected_vertex_subset_count_through graph v = tally (one v) 0 15 := by
  rw [←fam_value _ (one_lt v),show decode 15 (one v)={v} from singleton_decode v]
  classical
  unfold connected_vertex_subset_count_through
  apply congrArg Finset.card
  ext S
  simp [fam]

theorem pair_value (u v : Fin 15) :
    connected_vertex_subset_count_through_two graph u v = tally (two u v) 0 15 := by
  rw [←fam_value _ (two_lt u v),show decode 15 (two u v)=insert v {u} by
    simp only [two,one,add_decode,singleton_decode]]
  classical
  unfold connected_vertex_subset_count_through_two
  apply congrArg Finset.card
  ext S
  simp [fam,Finset.insert_subset_iff,Finset.singleton_subset_iff,and_comm,and_left_comm,and_assoc]

theorem triple_value (u v w : Fin 15) :
    (fam graph (fun S => (u∈S ∧ v∈S) ∧ w∈S)).card = tally (three u v w) 0 15 := by
  rw [←fam_value _ (three_lt u v w),show decode 15 (three u v w)=insert w (insert v {u}) by
    simp only [three,two,one,add_decode,singleton_decode]]
  apply congrArg Finset.card
  ext S
  simp [fam,Finset.insert_subset_iff,Finset.singleton_subset_iff,and_comm,and_left_comm,and_assoc]

theorem pair_after {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (r : W)
    (u v j : Fin 15) :
    (connected_vertex_subset_count_through_two (graph_glue_at_root graph K j r)
      (Sum.inl u) (Sum.inl v) : ℤ) =
      (tally (two u v) 0 15 : ℤ) + (tally (three u v j) 0 15 : ℤ) *
        ((connected_vertex_subset_count_through K r : ℤ)-1) := by
  classical
  let P := fun S : Finset (Fin 15) => u∈S ∧ v∈S
  have h := weighted_fam graph K j r P (fun L hL => ⟨u,hL.1⟩)
  have hl : (fam (graph_glue_at_root graph K j r) (fun S => P (glue_left_finset r S))).card =
    connected_vertex_subset_count_through_two (graph_glue_at_root graph K j r) (Sum.inl u) (Sum.inl v) := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S
    simp [fam,P,and_assoc]
  have hr : (fam graph P).card = connected_vertex_subset_count_through_two graph u v := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S
    simp [fam,P,and_assoc]
  rw [hl,hr,pair_value,triple_value] at h
  exact h

def coreRootValue (u j k : Fin 15) : ℤ :=
  (tally (one u) 0 15 : ℤ) + 172*(tally (two u j) 0 15 : ℤ) +
    172*(tally (two u k) 0 15 : ℤ) + 172^2*(tally (three u k j) 0 15 : ℤ)

def beforeValue (k j : Fin 15) : ℤ :=
  (tally (one k) 0 15 : ℤ) + 172*(tally (two k j) 0 15 : ℤ)

theorem left_root_after {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (r : W)
    (h : connected_vertex_subset_count_through K r=173) (u j : Fin 15) :
    (connected_vertex_subset_count_through (graph_glue_at_root graph K j r) (Sum.inl u):ℤ) =
      beforeValue u j := by
  rw [graph_glue_rooted_count,single_value,pair_value,h]
  dsimp [beforeValue]
  ring

theorem core_root_after {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (r : W)
    (h : connected_vertex_subset_count_through K r=173) (u j k : Fin 15) :
    (connected_vertex_subset_count_through
      (graph_glue_at_root (graph_glue_at_root graph K j r) K (Sum.inl k) r)
      (Sum.inl (Sum.inl u)):ℤ) = coreRootValue u j k := by
  rw [graph_glue_rooted_count,left_root_after K r h,pair_after,h]
  dsimp [beforeValue,coreRootValue]
  ring
end CoreCut1491
end

section
namespace CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
theorem tally_1 : tally 1 0 15=2752 := by rw [tally_packed]; decide +kernel
theorem tally_2 : tally 2 0 15=2752 := by rw [tally_packed]; decide +kernel
theorem tally_4 : tally 4 0 15=2752 := by rw [tally_packed]; decide +kernel
theorem tally_8 : tally 8 0 15=1604 := by rw [tally_packed]; decide +kernel
theorem tally_16 : tally 16 0 15=1604 := by rw [tally_packed]; decide +kernel
theorem tally_32 : tally 32 0 15=1604 := by rw [tally_packed]; decide +kernel
theorem tally_64 : tally 64 0 15=2145 := by rw [tally_packed]; decide +kernel
theorem tally_128 : tally 128 0 15=2145 := by rw [tally_packed]; decide +kernel
theorem tally_256 : tally 256 0 15=2145 := by rw [tally_packed]; decide +kernel
theorem tally_512 : tally 512 0 15=1891 := by rw [tally_packed]; decide +kernel
theorem tally_1024 : tally 1024 0 15=1891 := by rw [tally_packed]; decide +kernel
theorem tally_2048 : tally 2048 0 15=1891 := by rw [tally_packed]; decide +kernel
theorem tally_4096 : tally 4096 0 15=1891 := by rw [tally_packed]; decide +kernel
theorem tally_8192 : tally 8192 0 15=1891 := by rw [tally_packed]; decide +kernel
theorem tally_16384 : tally 16384 0 15=1891 := by rw [tally_packed]; decide +kernel
end CoreCut1491
end

theorem cut_three_ear_core_single_root_counts (u : Fin 15) : connected_vertex_subset_count_through cut_three_ear_subdivision_core u=(![2752,2752,2752,1604,1604,1604,2145,2145,2145,1891,1891,1891,1891,1891,1891] : Fin 15 → ℕ) u := by
  rw [show connected_vertex_subset_count_through cut_three_ear_subdivision_core u=CoreCut1491.tally (CoreCut1491.one u) 0 15 from CoreCut1491.single_value u]
  fin_cases u
  · exact CoreCut1491.tally_1
  · exact CoreCut1491.tally_2
  · exact CoreCut1491.tally_4
  · exact CoreCut1491.tally_8
  · exact CoreCut1491.tally_16
  · exact CoreCut1491.tally_32
  · exact CoreCut1491.tally_64
  · exact CoreCut1491.tally_128
  · exact CoreCut1491.tally_256
  · exact CoreCut1491.tally_512
  · exact CoreCut1491.tally_1024
  · exact CoreCut1491.tally_2048
  · exact CoreCut1491.tally_4096
  · exact CoreCut1491.tally_8192
  · exact CoreCut1491.tally_16384
