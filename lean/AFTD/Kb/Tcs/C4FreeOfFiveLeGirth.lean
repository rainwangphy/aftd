import AFTD.Prelude

/-!
# c4_free_of_five_le_girth

Topic: graphs   Node: 3a137b645005

Provenance: helper lemma. arXiv:2612.32930

If a simple graph G has girth at least 5, then G contains no cycle of length 4.
-/

/-- A graph of girth at least 5 has no 4-cycles. -/
theorem c4_free_of_five_le_girth {V : Type*} (G : SimpleGraph V) (hg : 5 ≤ G.girth) :
    ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≠ 4 := by
  intro v p hp hlen
  have h := SimpleGraph.girth_le_length hp
  omega
