import AFTD.Prelude
import AFTD.Kb.Tcs.HermiteMapEvalNeg

/-!
# hermite_map_isRoot_neg

Topic: online_algorithms   Node: da6d2e5d0a01

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

For every order n the real probabilists' Hermite polynomial vanishes at -z exactly when it vanishes at z.
-/

-- none

/-- Root symmetry of the mapped probabilists' Hermite polynomials: `-z` is a root iff `z` is. -/
theorem hermite_map_isRoot_neg (n : ℕ) (z : ℝ) :
    ((Polynomial.hermite n).map (Int.castRingHom ℝ)).IsRoot (-z) ↔
      ((Polynomial.hermite n).map (Int.castRingHom ℝ)).IsRoot z := by
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, hermite_map_eval_neg]
  simp
