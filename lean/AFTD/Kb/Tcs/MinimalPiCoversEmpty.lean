import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalPiCovers

/-!
# minimal_pi_covers_empty

Topic: combinatorics   Node: 4dacc70a8c45

Provenance: helper lemma. arXiv:2612.27071

The empty hypergraph has no minimal $(p,i)$-covers when $p+i > 0$.
-/

/-- The empty hypergraph has no minimal (p,i)-covers when p+i > 0. -/
theorem minimal_pi_covers_empty {V : Type*} [DecidableEq V] (p i : ℕ) (hpos : 0 < p + i) :
    minimal_pi_covers (∅ : Finset (Finset V)) p i = ∅ := by
  simp [minimal_pi_covers]
  omega
