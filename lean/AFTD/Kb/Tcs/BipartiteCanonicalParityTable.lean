import AFTD.Prelude

/-!
# bipartite_canonical_parity_table

Topic: graphs   Node: 230357d62fde

Provenance: helper lemma. step towards bipartite_odd_four_cycle_parity_upper_bound

The canonical bipartite odd four-cycle parity table on m and n vertices: a pair of 2-subsets (p, q) is in the table if their residue sum vectors X, Y in (ZMod 2)^3 satisfy X = Y when both are non-zero, or X 0 = Y 0 otherwise.
-/

/-- Canonical bipartite odd four-cycle parity table on m and n vertices defined by residue lifting modulo 8 to (ZMod 2)^3. -/
def bipartite_canonical_parity_table (m n : ℕ) : Finset (Finset (Fin m) × Finset (Fin n)) := { x ∈ (Finset.univ : Finset (Fin m)).powersetCard 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2 |
    let X : Fin 3 → ZMod 2 := x.1.sum (fun u i => ↑((u.val % 8) >>> i.val &&& 1))
    let Y : Fin 3 → ZMod 2 := x.2.sum (fun v i => ↑((v.val % 8) >>> i.val &&& 1))
    if X ≠ 0 ∧ Y ≠ 0 then X = Y else X 0 = Y 0 }
