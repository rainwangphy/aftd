import AFTD.Prelude
import AFTD.Kb.Tcs.EtradeGamma
import AFTD.Kb.Tcs.EtradeMu

/-!
# etrade_alpha

Topic: combinatorics   Node: 56325b21d970

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

The eigenfunction attached to a trade: alpha(z) = gamma(z) + mu(z), the signed centre incidence plus the signed midword incidence.
-/

/-- alpha = gamma + mu, the {0, ±1}-valued eigenvalue-1 eigenfunction of Q_{n+1} attached to a trade. -/
def etrade_alpha {N : ℕ} (X Y : Finset (Finset (Fin N → ZMod 2))) (z : Fin N → ZMod 2) : ℝ := etrade_gamma X Y z + etrade_mu X Y z
