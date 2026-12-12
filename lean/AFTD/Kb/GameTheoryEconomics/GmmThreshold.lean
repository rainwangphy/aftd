import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmB
import AFTD.Kb.GameTheoryEconomics.GmmRk

/-!
# gmm_threshold

Topic: social_choice   Node: 8a03e7a8fc77

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

For n, k with Fin n nonempty, a valuation profile and preference orders, gmm_threshold n k v succ ℓ is B divided by the ℓ-th power of the root factor r = gmm_rk n k.
-/

/-- The level-`ℓ` threshold `τ_ℓ = B / r^ℓ` of Mechanism 3.1 (the internal `threshold`). -/
noncomputable def gmm_threshold (n k : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) (ℓ : ℕ) : NNReal := gmm_B n v succ / (Real.toNNReal (gmm_rk n k) ^ ℓ)
