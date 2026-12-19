import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMod6Flow
import AFTD.Kb.Tcs.BidirectedBalancedMod6
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSumVertices
import AFTD.Kb.Tcs.BidirectedOrientedNegativeSum
import AFTD.Kb.Tcs.BidirectedIncidence
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_balanced_mod6_oriented_sum_dvd

Topic: graphs   Node: 20e006f1dd0e

Provenance: helper lemma. Transfer lemmas for the prescribed congruent eight-flow lift, arXiv:2612.06685, Appendix A. Uses the sufficient lifting bound from OP-3300.

A balanced modular six-flow has oriented negative-edge sum divisible by six when the residues are represented by their least nonnegative integers and the end directions by Booleans.
-/

open Finset
namespace SignedSix
variable {V E : Type*} [Fintype E] [DecidableEq V]

def out (s : E → ℤ) (e : E) := decide (s e=1)

theorem net (G : BidirectedMultigraph V E) (x : E → ℤ) (v : V) :
    bidirected_multigraph_net_flow G.src G.tgt (out G.srcDir) (out G.tgtDir) x v =
      ∑ e, bidirected_incidence G e v * x e := by
  unfold bidirected_multigraph_net_flow
  apply sum_congr rfl; intro e _
  rcases G.srcDir_mem e with h|h <;> rcases G.tgtDir_mem e with k|k <;>
    simp [out,bidirected_incidence,h,k,add_mul,ite_mul]

theorem flow (G : BidirectedMultigraph V E) (f : E → ZMod 6)
    (hf : bidirected_mod6_flow G f) (v : V) :
    (6 : ℤ) ∣ bidirected_multigraph_net_flow G.src G.tgt (out G.srcDir) (out G.tgtDir)
      (fun e => ((f e).val : ℤ)) v := by
  rw [net]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using hf v

omit [DecidableEq V] in
theorem even_sum (G : BidirectedMultigraph V E) (f : E → ZMod 6) (hb : bidirected_balanced_mod6 G f) :
    (2 : ℤ) ∣ bidirected_oriented_negative_sum (out G.srcDir) (out G.tgtDir)
      (fun e => ((f e).val : ℤ)) := by
  classical
  let P (e : E) := G.srcDir e * G.tgtDir e = 1 ∧ (f e).val % 2 = 1
  let a (e : E) : ℤ := if out G.srcDir e = out G.tgtDir e then
      (if out G.srcDir e then ((f e).val : ℤ) else -((f e).val : ℤ)) else 0
  have h (e : E) : (2 : ℤ) ∣ a e - (if P e then 1 else 0) := by
    dsimp only [P,a,out]
    generalize (f e).val = n
    rcases G.srcDir_mem e with l|l <;> rcases G.tgtDir_mem e with r|r <;>
      simp [l,r] <;> split_ifs <;> omega
  have hsub := dvd_sum (s:=univ) (fun e _ => h e)
  rw [sum_sub_distrib,sum_boole] at hsub
  have hcard : (2 : ℤ) ∣ ((univ.filter P).card : ℤ) := by
    apply Int.ofNat_dvd_natCast.mpr
    exact even_iff_two_dvd.mp hb
  have hfull:=dvd_add hsub hcard
  rw [sub_add_cancel] at hfull
  exact hfull
end SignedSix

open SignedSix Finset in
theorem bidirected_balanced_mod6_oriented_sum_dvd {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : BidirectedMultigraph V E) (f : E → ZMod 6)
    (hf : bidirected_mod6_flow G f) (hb : bidirected_balanced_mod6 G f) :
    (6 : ℤ) ∣ bidirected_oriented_negative_sum (out G.srcDir) (out G.tgtDir)
      (fun e => ((f e).val : ℤ)) := by
  classical
  let u:=out G.srcDir
  let w:=out G.tgtDir
  let r:=fun e => ((f e).val : ℤ)
  have d : (6 : ℤ) ∣ ∑ v,bidirected_multigraph_net_flow G.src G.tgt u w r v :=
    dvd_sum (fun v _ => SignedSix.flow G f hf v)
  have twice : (6 : ℤ) ∣ 2*bidirected_oriented_negative_sum u w r := by
    rw [bidirected_multigraph_net_flow_sum_vertices] at d
    unfold bidirected_oriented_negative_sum
    rw [mul_sum]
    convert d using 1
    apply sum_congr rfl; intro e _
    cases h : u e <;> cases k : w e <;> simp [two_mul]
  have even : (2 : ℤ) ∣ bidirected_oriented_negative_sum u w r := SignedSix.even_sum G f hb
  change (6 : ℤ) ∣ bidirected_oriented_negative_sum u w r
  omega
