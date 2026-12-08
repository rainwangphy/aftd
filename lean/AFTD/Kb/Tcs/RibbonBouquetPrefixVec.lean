import AFTD.Prelude

/-!
# ribbon_bouquet_prefix_vec

Topic: graphs   Node: 2f66e97dde48

Provenance: formalization of a published result. Source: arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Section 1, Eq. (1)

Given a word represented as a function w : Fin (2 * n) → Fin n and an index i : Fin (2 * n + 1), ribbon_bouquet_prefix_vec w i is the function from Fin n to ZMod 2 mapping each e : Fin n to the parity (cardinality modulo 2) of the set of indices k : Fin (2 * n) satisfying k.val < i.val and w k = e.
-/

/-- The prefix parity vector p_i in (ZMod 2)^n of a word w at gap index i. -/
def ribbon_bouquet_prefix_vec {n : ℕ} (w : Fin (2 * n) → Fin n) (i : Fin (2 * n + 1)) :
    Fin n → ZMod 2 := fun e => ((Finset.univ.filter (fun k : Fin (2 * n) => k.val < i.val ∧ w k = e)).card : ZMod 2)
