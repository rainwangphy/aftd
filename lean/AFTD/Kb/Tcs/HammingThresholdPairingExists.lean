import AFTD.Prelude
import AFTD.Kb.Tcs.HammingGenericFullCoefficientThreshold
import AFTD.Kb.Tcs.HammingGenericExteriorTopCoefficient
import AFTD.Kb.Tcs.HammingGenericInjectionFractionFieldThreshold
import AFTD.Kb.Tcs.HammingThresholdPairingOfExteriorIdentity

/-!
# hamming_threshold_pairing_exists

Topic: combinatorics   Node: bf960996cca9

Provenance: helper lemma. https://arxiv.org/html/2607.17261v1, Section 3, binary specialization

Over the rational function field in n(r+1) variables over the two-element field, binary words admit encodings in a 2^(r+1)-dimensional vector space and a bilinear pairing that vanishes exactly when their Hamming distance is at most r.
-/

theorem hamming_threshold_pairing_exists (n r : ℕ) : let K := FractionRing (MvPolynomial (Fin n × Fin (r + 1)) (ZMod 2)); ∃ (P : (Fin n → Bool) → (Finset (Fin (r + 1)) → K)) (B : LinearMap.BilinForm K (Finset (Fin (r + 1)) → K)), ∀ x y, B (P x) (P y) = 0 ↔ hammingDist x y ≤ r := by
  apply hamming_threshold_pairing_of_exterior_identity n r
  intro W
  exact hamming_generic_exterior_top_coefficient n (r+1) W
