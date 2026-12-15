import AFTD.Prelude

/-!
# candidate_iso_test_value

Topic: streaming   Node: 37ea3ca65ea7

Provenance: formalization of a published result. Source: arXiv:2612.18900 Lemma 4.13 -- A Polynomial Randomized-Deterministic Space Separation for Streaming Graph Isomorphism

For n × n matrices G and H over ZMod p, a permutation π of Fin n, and an element z in ZMod p, the test value is ∑_{j : Fin n} (H y)[π(j)] x[j] - ∑_{j : Fin n} y[π(j)] (G x)[j], where x[j] = z^(j.val) and y[j] = z^(n * j.val).
-/

/-- The polynomial-evaluation test value of a candidate permutation between graphs G and H at field point z. -/
def candidate_iso_test_value (n : ℕ) {p : ℕ} (G H : Matrix (Fin n) (Fin n) (ZMod p))
    (π : Equiv.Perm (Fin n)) (z : ZMod p) : ZMod p := open scoped BigOperators Matrix in
  (∑ j : Fin n, (H.mulVec (fun k : Fin n => z ^ (n * k.val))) (π j) * (z ^ j.val)) -
    (∑ j : Fin n, (z ^ (n * (π j).val)) * (G.mulVec (fun k : Fin n => z ^ k.val)) j)
