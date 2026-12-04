import AFTD.Prelude
import AFTD.Kb.Tcs.CutEndBeadExteriorCount
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCountAny
import AFTD.Kb.Tcs.BeadEndpointChooseParameters
import AFTD.Kb.Tcs.BeadEndpointTransferFromFormula
import AFTD.Kb.Tcs.BeadFiveBlockRecurrenceArithmetic
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutEndGadget

/-!
# cut_antipodal_end_bead_absorption_arbitrary_exterior

Topic: graphs   Node: 26c55ee5aec0

Provenance: helper lemma. Structural reduction for Conjecture 1, arXiv:2612.00029, section 8.4.

An end gadget reached by any number of bridges strictly absorbs an antipodal cycle whenever its rooted count is no larger than that of the arbitrary exterior on the far side.
-/

section
namespace CycleCut1491
theorem exterior_signature {V : Type*} [Fintype V] [DecidableEq V]
    (a l k : ℕ) (ha : 2≤a) (hk : 2≤k) (H : SimpleGraph V) (v : V) :
    let y := (connected_vertex_subset_count_through H v : ℤ)-1
    (cut_end_bead_exterior_count a l k ha hk H v : ℤ) =
      bead_count_expression (a*(a-1)/2 : ℕ) y (k*(k-1)/2 : ℕ) l 0 (1+(k-1)*(k-1)/4 : ℕ) k
        (if a=3 then 1 else 0) (2*y+1-(connected_vertex_subset_count H : ℤ)) := by
  dsimp only [cut_end_bead_exterior_count]
  repeat rw [graph_glue_connected_induced_count]
  repeat rw [graph_glue_right_rooted_count_any]
  obtain ⟨ea,er⟩ := end_signature a ha
  obtain ⟨pn,pz,pl,pp⟩ := path_signature l
  obtain ⟨cn,cz,ca,cp⟩ := cycle_signature k hk
  rw [ea,er,pn,pz,pl,pp,cn,cz,ca,cp]
  rw [←bead_five_block_recurrence_arithmetic]
  ring

theorem absorb_relaxed (a k l : ℕ) (ha : 2 ≤ a) (hk : 3 ≤ k)
    (y db : ℤ) (hside : ((a*(a-1)/2 : ℕ) : ℤ)+l ≤ y) :
    bead_count_expression ((a+k-2)*(a+k-2-1)/2 : ℕ) y 1 l 0 1 2
      (if a+k-2=3 then 1 else 0) db <
    bead_count_expression (a*(a-1)/2 : ℕ) y (k*(k-1)/2 : ℕ) l 0
      (1+(k-1)*(k-1)/4 : ℕ) k (if a=3 then 1 else 0) db := by
  let x : ℤ := (a*(a-1)/2 : ℕ)
  let xp : ℤ := ((a+k-2)*(a+k-2-1)/2 : ℕ)
  let z : ℤ := (k*(k-1)/2 : ℕ)
  let t : ℤ := (k-2 : ℕ)
  let T : ℤ := ((k-2)*(k-2-1)/2 : ℕ)
  let q : ℤ := ((k-1)*(k-1)/4 : ℕ)
  let da : ℤ := if a=3 then 1 else 0
  let dap : ℤ := if a+k-2=3 then 1 else 0
  have hp := bead_endpoint_choose_parameters a k ha hk
  dsimp only at hp
  change 2*x = (a : ℤ)*((a : ℤ)-1) ∧ xp=x+(a : ℤ)*t+T ∧
    z=1+2*t+T ∧ 2*T=t*(t-1) ∧ 1≤t ∧ 0≤T ∧ t≤q at hp
  obtain ⟨hx,hxp,hz,htri,ht,hT,hq⟩ := hp
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hl : (0 : ℤ) ≤ l := by positivity
  have hda : 0 ≤ da ∧ da ≤ 1 := by dsimp [da]; split <;> norm_num
  have hdap : 0 ≤ dap ∧ dap ≤ 1 := by dsimp [dap]; split <;> norm_num
  have htwo : (a : ℤ)=2 → da=0 := by
    intro hh
    have : a=2 := by exact_mod_cast hh
    simp [da,this]
  have hmain := bead_endpoint_transfer_from_formula a x y t T q l 0 da dap db
    ha' hx ht hT hq hl (by simpa only [add_zero] using hside) hda hdap htwo htri
  rw [←hxp, ←hz] at hmain
  have hk' : (k : ℤ)=t+2 := by dsimp [t]; omega
  rw [←hk'] at hmain
  simpa only [x,xp,z,t,T,q,da,dap,Nat.cast_add,Nat.cast_one] using hmain

theorem exterior {V : Type*} [Fintype V] [DecidableEq V]
    (a l k : ℕ) (ha : 2≤a) (hk : 3≤k) (H : SimpleGraph V) (v : V)
    (hside : 1+a*(a-1)/2+l ≤ connected_vertex_subset_count_through H v) :
    cut_end_bead_exterior_count (a+k-2) l 2 (by omega) (by decide) H v <
    cut_end_bead_exterior_count a l k ha (by omega) H v := by
  have h := absorb_relaxed a k l ha hk ((connected_vertex_subset_count_through H v : ℤ)-1)
    (2*((connected_vertex_subset_count_through H v : ℤ)-1)+1-(connected_vertex_subset_count H : ℤ))
    (by omega)
  have hL := exterior_signature (a+k-2) l 2 (by omega) (by decide) H v
  have hR := exterior_signature a l k ha (by omega) H v
  dsimp only at hL hR
  norm_num only at hL
  exact_mod_cast (show (cut_end_bead_exterior_count (a+k-2) l 2 _ _ H v : ℤ) <
    (cut_end_bead_exterior_count a l k _ _ H v : ℤ) by rw [hL,hR]; exact h)
end CycleCut1491
end

theorem cut_antipodal_end_bead_absorption_arbitrary_exterior {V : Type*} [Fintype V] [DecidableEq V]
    (a l k : ℕ) (ha : 2≤a) (hk : 3≤k) (H : SimpleGraph V) (v : V)
    (hside : 1+a*(a-1)/2+l ≤ connected_vertex_subset_count_through H v) :
    cut_end_bead_exterior_count (a+k-2) l 2 (by omega) (by decide) H v <
    cut_end_bead_exterior_count a l k ha (by omega) H v := by exact CycleCut1491.exterior a l k ha hk H v hside
