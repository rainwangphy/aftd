import AFTD.Prelude
import AFTD.Kb.Tcs.CutChainOneAntipodalBead
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutVertexOneBeadEndpointTransferArithmetic
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.BeadEndpointTransferGivenGraphFormula

/-!
# cut_chain_one_antipodal_bead_endpoint_transfer

Topic: graphs   Node: 6d48695639be

Provenance: helper lemma. General-position internal bead comparison toward arXiv:2612.00029, Conjecture 1; extends the local four-cut-vertex bead comparison to arbitrary path lengths.

For a connected chain with c at least two spine cut vertices, end gadget sizes a and b at least two, and one antipodal k-cycle bead replacing spine edge p to p+1 with k at least three, transfer its k-2 non-spine vertices into the left gadget. If the left rooted excess a(a-1)/2+p is at most the right rooted excess b(b-1)/2+(c-2-p), this strictly reduces the number of nonempty connected induced vertex sets.
-/

theorem cut_chain_one_antipodal_bead_endpoint_transfer (n c a b k p : ℕ)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 3 ≤ k)
    (hp : p+1 < c) (hn : a+b+c+k = n+4)
    (hside : a*(a-1)/2+p ≤ b*(b-1)/2+(c-2-p)) :
    connected_vertex_subset_count (cut_chain_graph n c (a+k-2) b) <
      connected_vertex_subset_count (cut_chain_one_antipodal_bead n c a b k p) := by exact CycleCut1491.transfer n c a b k p hc ha hb hk hp hn hside
