import AFTD.Prelude

/-!
# tight_path_edge

Topic: combinatorics   Node: bded207a435f

Provenance: formalization of a published result. Source: arXiv:2612.37026, Section 1, p. 3

For an ordering of vertices v : Fin (n + k - 1) → Fin N, the i-th edge of the tight monotone path is the k-element subset {v(i), v(i+1), ..., v(i+k-1)} of Fin N.
-/

/-- The i-th edge of an n-edge tight monotone path of uniformity k given by vertex sequence v. -/
def tight_path_edge {n k N : ℕ} (v : Fin (n + k - 1) → Fin N) (i : Fin n) : Finset (Fin N) := Finset.univ.image (fun j : Fin k => v ⟨i.val + j.val, by omega⟩)
