import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_common_certificate

Topic: fair_division   Node: 49aab253d817

Provenance: formalization of a published result. Source: arXiv:2612.44756 Section 4.1

For n agents and m indivisible goods with bundle valuations v, an allocation Y is a common certificate for agent r with respect to an allocation σ if r receives the same bundle in Y as in σ, r does not strongly envy any other agent i in Y (for every other agent i and each good g in i's bundle in Y, r values her own bundle at least as much as i's bundle with g removed), and no other agent i strongly envies r in Y (for every other agent i and each good g in r's bundle, i values her own bundle in Y at least as much as r's bundle with g removed).
-/

/-- An allocation Y is a common certificate for agent r in allocation σ if r's bundle is preserved, r does not strongly envy any other agent in Y, and no other agent strongly envies r in Y. -/
def is_common_certificate {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (σ Y : Fin m → Fin n) (r : Fin n) : Prop :=
  bundle_of Y r = bundle_of σ r ∧
  (∀ i : Fin n, i ≠ r → ∀ g ∈ bundle_of Y i, v r ((bundle_of Y i).erase g) ≤ v r (bundle_of Y r)) ∧
  (∀ i : Fin n, i ≠ r → ∀ g ∈ bundle_of Y r, v i ((bundle_of Y r).erase g) ≤ v i (bundle_of Y i))
