import AFTD.Prelude
import AFTD.Kb.Tcs.GraphFiveBlockChainCount
import AFTD.Kb.Tcs.BeadFiveBlockRecurrenceArithmetic
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# bead_five_block_signature_count

Topic: graphs   Node: d6138d3e595e

Provenance: helper lemma. Five-block path count toward arXiv:2612.00029, Conjecture 1.

A chain of five glued graphs with the listed block signatures has the explicit one-bead count.
-/

theorem bead_five_block_signature_count
    {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (GA : SimpleGraph A) (GB : SimpleGraph B) (GC : SimpleGraph C)
    (GD : SimpleGraph D) (GE : SimpleGraph E)
    (a : A) (b0 b1 : B) (c0 c1 : C) (d0 d1 : D) (e : E)
    (x y z l r q k da db : ℤ)
    (hA : (connected_vertex_subset_count GA : ℤ) = 2*x+1-da ∧
      (connected_vertex_subset_count_through GA a : ℤ)=x+1)
    (hB : (connected_vertex_subset_count GB : ℤ) = 1+l*(l+3)/2 ∧
      (connected_vertex_subset_count_through GB b0 : ℤ)=l+1 ∧
      (connected_vertex_subset_count_through GB b1 : ℤ)=l+1 ∧
      (connected_vertex_subset_count_through_two GB b0 b1 : ℤ)=1)
    (hC : (connected_vertex_subset_count GC : ℤ) = k*(k-1)+1 ∧
      (connected_vertex_subset_count_through GC c0 : ℤ)=z+1 ∧
      (connected_vertex_subset_count_through GC c1 : ℤ)=z+1 ∧
      (connected_vertex_subset_count_through_two GC c0 c1 : ℤ)=q)
    (hD : (connected_vertex_subset_count GD : ℤ) = 1+r*(r+3)/2 ∧
      (connected_vertex_subset_count_through GD d0 : ℤ)=r+1 ∧
      (connected_vertex_subset_count_through GD d1 : ℤ)=r+1 ∧
      (connected_vertex_subset_count_through_two GD d0 d1 : ℤ)=1)
    (hE : (connected_vertex_subset_count GE : ℤ) = 2*y+1-db ∧
      (connected_vertex_subset_count_through GE e : ℤ)=y+1) :
    let L := graph_glue_at_root GA GB a b0
    let lroot := graph_glue_right_vertex a b0 b1
    let M := graph_glue_at_root L GC lroot c0
    let mroot := graph_glue_right_vertex lroot c0 c1
    let R := graph_glue_at_root M GD mroot d0
    let rroot := graph_glue_right_vertex mroot d0 d1
    let F := graph_glue_at_root R GE rroot e
    (connected_vertex_subset_count F : ℤ) = bead_count_expression x y z l r q k da db := by
  have h := graph_five_block_chain_count GA GB GC GD GE a b0 b1 c0 c1 d0 d1 e
  dsimp only at h ⊢
  rw [h]
  rw [hA.1,hA.2,hB.1,hB.2.1,hB.2.2.1,hB.2.2.2,
      hC.1,hC.2.1,hC.2.2.1,hC.2.2.2,
      hD.1,hD.2.1,hD.2.2.1,hD.2.2.2,hE.1,hE.2]
  have hr := bead_five_block_recurrence_arithmetic x y z l r q k da db
  nlinarith only [hr]
