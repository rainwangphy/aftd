import AFTD.Prelude

/-!
# ecapsule_mid_set

Topic: combinatorics   Node: 87f577f6bf3c

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

The set of midwords of the e-capsule with centre pair P: the vertices of Q_N at Hamming distance 1 from every centre in P.
-/

/-- Midwords of an e-capsule: vertices adjacent to all of its centres. -/
def ecapsule_mid_set (N : ℕ) (P : Finset (Fin N → ZMod 2)) : Finset (Fin N → ZMod 2) := Finset.univ.filter (fun z => ∀ a ∈ P, hammingDist a z = 1)
