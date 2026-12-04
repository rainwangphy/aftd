import AFTD.Prelude
import AFTD.Kb.Tcs.CutChainOneAntipodalBead
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutEndGadgetConnectedCount
import AFTD.Kb.Tcs.CutEndGadgetRootedCount
import AFTD.Kb.Tcs.CycleGraphAntipodalConnectedVertexSubsetCount
import AFTD.Kb.Tcs.PathGraphConnectedVertexSubsetCount
import AFTD.Kb.Tcs.PathGraphEndpointPairConnectedCount
import AFTD.Kb.Tcs.BeadFiveBlockSignatureCount
import AFTD.Kb.Tcs.CutChainOneBeadGluingIso
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountIso
import AFTD.Kb.Tcs.BeadEndpointTransferGivenGraphFormula
import AFTD.Kb.Tcs.PathGraphEndpointConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutEndGadget

/-!
# cut_chain_one_bead_connected_set_formula

Topic: graphs   Node: a5ade5507f7a

Provenance: helper lemma. Rooted gluing formula for the one-bead path construction toward arXiv:2612.00029, Conjecture 1.

For the indexed chain with endpoint gadget sizes a,b, a block of size k at spine edge p, c spine cut vertices, and n=a+b+c+k-4 vertices, the count of nonempty connected induced vertex sets is the displayed exact formula in terms of endpoint sizes, path lengths, and the antipodal two-root count. This includes k=2, a bridge.
-/

section
namespace CycleCut1491
theorem path_signature (m : ℕ) :
    (connected_vertex_subset_count (SimpleGraph.pathGraph (m+1)) : ℤ) =
      1+(m:ℤ)*(m+3)/2 ∧
    (connected_vertex_subset_count_through (SimpleGraph.pathGraph (m+1)) ⟨0,by omega⟩ : ℤ) = m+1 ∧
    (connected_vertex_subset_count_through (SimpleGraph.pathGraph (m+1)) ⟨m,by omega⟩ : ℤ) = m+1 ∧
    (connected_vertex_subset_count_through_two (SimpleGraph.pathGraph (m+1))
      ⟨0,by omega⟩ ⟨m,by omega⟩ : ℤ) = 1 := by
  rw [path_graph_connected_vertex_subset_count (m+1) (by omega),
    path_graph_endpoint_connected_vertex_subset_count (m+1) (by omega),path_last,
    path_graph_endpoint_pair_connected_count]
  push_cast
  have he : ((m:ℤ)+1)*(m+1+1) = (m:ℤ)*(m+3)+2 := by ring
  refine ⟨?_,rfl,rfl,trivial⟩
  rw [he]
  omega

theorem end_signature (n : ℕ) (hn : 2≤n) :
    (connected_vertex_subset_count (cut_end_gadget n hn) : ℤ) =
      2*((n*(n-1)/2 : ℕ) : ℤ)+1-(if n=3 then 1 else 0) ∧
    (connected_vertex_subset_count_through (cut_end_gadget n hn) ⟨0,by omega⟩ : ℤ) =
      ((n*(n-1)/2 : ℕ) : ℤ)+1 := by
  rw [gadget_total,gadget_root]
  have he := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)
  split <;> omega

theorem cycle_signature (k : ℕ) (hk : 2≤k) :
    (connected_vertex_subset_count (SimpleGraph.cycleGraph k) : ℤ) = (k:ℤ)*(k-1)+1 ∧
    (connected_vertex_subset_count_through (SimpleGraph.cycleGraph k) ⟨0,by omega⟩ : ℤ) =
      ((k*(k-1)/2 : ℕ) : ℤ)+1 ∧
    (connected_vertex_subset_count_through (SimpleGraph.cycleGraph k) ⟨k/2,by omega⟩ : ℤ) =
      ((k*(k-1)/2 : ℕ) : ℤ)+1 ∧
    (connected_vertex_subset_count_through_two (SimpleGraph.cycleGraph k)
      ⟨0,by omega⟩ ⟨k/2,by omega⟩ : ℤ) = ((1+(k-1)*(k-1)/4 : ℕ) : ℤ) := by
  rw [total k hk,rooted k hk,rooted k hk,antipodal k hk]
  constructor
  · push_cast [Nat.cast_sub (show 1≤k by omega)]
    ring
  · omega

theorem bead (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k) (hp : p+1<c) (hn : a+b+c+k=n+4) :
    (connected_vertex_subset_count (cut_chain_one_antipodal_bead n c a b k p) : ℤ) =
      bead_count_expression (a*(a-1)/2 : ℕ) (b*(b-1)/2 : ℕ) (k*(k-1)/2 : ℕ)
        p (c-2-p : ℕ) (1+(k-1)*(k-1)/4 : ℕ) k (if a=3 then 1 else 0) (if b=3 then 1 else 0) := by
  let r := c-2-p
  obtain ⟨iso⟩ := cut_chain_one_bead_gluing_iso n c a b k p hc ha hb hk hp hn
  rw [connected_vertex_subset_count_iso _ _ iso]
  exact bead_five_block_signature_count (cut_end_gadget a ha) (SimpleGraph.pathGraph (p+1))
    (SimpleGraph.cycleGraph k) (SimpleGraph.pathGraph (r+1)) (cut_end_gadget b hb)
    ⟨0,by omega⟩ ⟨0,by omega⟩ ⟨p,by omega⟩ ⟨0,by omega⟩ ⟨k/2,by omega⟩
    ⟨0,by omega⟩ ⟨r,by omega⟩ ⟨0,by omega⟩ _ _ _ _ _ _ _ _ _
    (end_signature a ha) (path_signature p) (cycle_signature k hk)
    (path_signature r) (end_signature b hb)

theorem transfer (n c a b k p : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b)
    (hk : 3≤k) (hp : p+1<c) (hn : a+b+c+k=n+4)
    (hside : a*(a-1)/2+p ≤ b*(b-1)/2+(c-2-p)) :
    connected_vertex_subset_count (cut_chain_graph n c (a+k-2) b) <
      connected_vertex_subset_count (cut_chain_one_antipodal_bead n c a b k p) :=
  bead_endpoint_transfer_given_graph_formula bead n c a b k p hc ha hb hk hp hn hside
end CycleCut1491
end

theorem cut_chain_one_bead_connected_set_formula (n c a b k p : ℕ)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hp : p+1 < c) (hn : a+b+c+k = n+4) :
    let x : ℤ := (a*(a-1)/2 : ℕ)
    let y : ℤ := (b*(b-1)/2 : ℕ)
    let z : ℤ := (k*(k-1)/2 : ℕ)
    let l : ℤ := p
    let r : ℤ := (c-2-p : ℕ)
    let q : ℤ := (1+(k-1)*(k-1)/4 : ℕ)
    (connected_vertex_subset_count (cut_chain_one_antipodal_bead n c a b k p) : ℤ) =
      (2*x+1-(if a=3 then 1 else 0)+l*(x+2)+l*(l-1)/2) +
      (2*y+1-(if b=3 then 1 else 0)+r*(y+2)+r*(r-1)/2) +
      (k : ℤ)*((k : ℤ)-1)-1+(x+l+y+r)*z+(x+l)*(y+r)*q := by exact CycleCut1491.bead n c a b k p hc ha hb hk hp hn
