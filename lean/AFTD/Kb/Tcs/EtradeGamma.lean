import AFTD.Prelude
import AFTD.Kb.Tcs.IsEcapsuleTrade

/-!
# etrade_gamma

Topic: combinatorics   Node: e93eb48b9c13

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

For a pair of collections X, Y of centre pairs and a vertex z, gamma(z) is the number of capsules of X having z as a centre minus the number of capsules of Y having z as a centre.
-/

/-- Signed centre-incidence function gamma = chi_{C_X} - chi_{C_Y} of a trade in Q_N. -/
def etrade_gamma {N : ℕ} (X Y : Finset (Finset (Fin N → ZMod 2))) (z : Fin N → ZMod 2) : ℝ := by
  classical
  exact ((X.filter (fun P => z ∈ P)).card : ℝ) - ((Y.filter (fun P => z ∈ P)).card : ℝ)
