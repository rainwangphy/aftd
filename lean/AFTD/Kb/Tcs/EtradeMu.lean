import AFTD.Prelude
import AFTD.Kb.Tcs.EcapsuleMidSet
import AFTD.Kb.Tcs.IsEcapsuleTrade

/-!
# etrade_mu

Topic: combinatorics   Node: 0a60c8ef69af

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

For a pair of collections X, Y of centre pairs and a vertex z, mu(z) is the number of capsules of X having z as a midword minus the number of capsules of Y having z as a midword.
-/

/-- Signed midword-incidence function mu = chi_{M_X} - chi_{M_Y} of a trade in Q_N. -/
def etrade_mu {N : ℕ} (X Y : Finset (Finset (Fin N → ZMod 2))) (z : Fin N → ZMod 2) : ℝ := by
  classical
  exact ((X.filter (fun P => z ∈ ecapsule_mid_set N P)).card : ℝ) -
    ((Y.filter (fun P => z ∈ ecapsule_mid_set N P)).card : ℝ)
