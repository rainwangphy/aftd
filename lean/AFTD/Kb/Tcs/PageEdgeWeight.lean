import AFTD.Prelude

/-!
# page_edge_weight

Topic: graphs   Node: 35090128d50c

Provenance: formalization of a published result. Source: arXiv:2612.44632 Section 1.2

For natural numbers n and m and an edge f in Sym2 (Fin n), page_edge_weight n m f is the sum for i in Finset.range m of min (min ℓ(f) o(f)) i, where ℓ(f) is the number of vertices strictly between the endpoints of f along the spine and o(f) is the number of other vertices.
-/

/-- The weight w_m(f) of an edge f in a 1-page drawing on Fin n, defined as the sum over i from 0 to m-1 of min(min ℓ(f) o(f)) i. -/
def page_edge_weight (n m : ℕ) (f : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun u v =>
    let a := min u.val v.val
    let b := max u.val v.val
    let ell := b - a - 1
    let o := a + (n - 1 - b)
    ∑ i ∈ Finset.range m, min (min ell o) i,
    fun u v => by simp [min_comm, max_comm]⟩ f
