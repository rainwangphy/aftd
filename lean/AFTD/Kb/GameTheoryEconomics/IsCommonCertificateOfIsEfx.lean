import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxAllocation
import AFTD.Kb.GameTheoryEconomics.IsCommonCertificate
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_common_certificate_of_is_efx

Topic: fair_division   Node: 4a67848d1129

Provenance: helper lemma. arXiv:2612.44756 Section 4.1

If an allocation σ is EFX under bundle valuations v, then for every agent r, σ itself is a common certificate for r with respect to σ.
-/

/-- Every EFX allocation is a common certificate for every agent with respect to itself. -/
theorem is_common_certificate_of_is_efx {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Fin m → Fin n) (hσ : is_efx_allocation v σ) (r : Fin n) :
    is_common_certificate v σ σ r := by
  refine ⟨rfl, fun i hi g hg => hσ r i hi.symm g hg, fun i hi g hg => hσ i r hi g hg⟩
