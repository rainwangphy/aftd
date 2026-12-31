import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation

/-!
# joint_epistemic_of_closed_menu

Topic: fair_division   Node: d05c7ac959d4

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Menu reduction from experiments 95273 and 95311, replayed in 95777, 95780 and 95800.

For monotone valuations and a distinguished agent r, suppose a nonempty list of complete allocations supplies forward certificates for every other agent, reverse certificates for r, and reverse witnesses for every other target against the known observers that also fix r’s seat. If every rival deletion is contained in some listed seat of r, joint EEFX and REEFX are possible.
-/

namespace EpistemicMenu
variable {n m : ℕ}

/-- The forward and reverse requirements that can be checked without agent r's valuation.
For a known target the reverse certificate keeps r's bundle fixed as well. -/
def Valid (v : Fin n → Finset (Fin m) → ℝ) (r : Fin n) (σ : Fin m → Fin n) : Prop :=
  (∀ i : Fin n, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of σ i)) ∧
  (∃ Y : Fin m → Fin n, bundle_of Y r = bundle_of σ r ∧
    ∀ j : Fin n, j ≠ r → ∀ g ∈ bundle_of σ r,
      v j ((bundle_of σ r).erase g) ≤ v j (bundle_of Y j)) ∧
  (∀ i : Fin n, i ≠ r → ∃ Y : Fin m → Fin n,
    bundle_of Y i = bundle_of σ i ∧ bundle_of Y r = bundle_of σ r ∧
    ∀ j : Fin n, j ≠ r → j ≠ i → ∀ g ∈ bundle_of σ i,
      v j ((bundle_of σ i).erase g) ≤ v j (bundle_of Y j))

/-- A nonempty menu of valid allocations. After deleting any good from any
rival bundle, the remainder fits into r's bundle in some menu entry. -/
def Closed (v : Fin n → Finset (Fin m) → ℝ) (r : Fin n)
    (C : Finset (Fin m → Fin n)) : Prop :=
  C.Nonempty ∧ (∀ σ ∈ C, Valid v r σ) ∧
  ∀ σ ∈ C, ∀ j : Fin n, j ≠ r → ∀ g ∈ bundle_of σ j,
    ∃ τ ∈ C, (bundle_of σ j).erase g ⊆ bundle_of τ r

end EpistemicMenu

theorem joint_epistemic_of_closed_menu {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n)
    (C : Finset (Fin m → Fin n)) (hc : EpistemicMenu.Closed v r C) :
    ∃ σ : Fin m → Fin n, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ := by
  obtain ⟨σ, hσ, best⟩ := Finset.exists_max_image C (fun τ => v r (bundle_of τ r)) hc.1
  obtain ⟨front, rev, fixed⟩ := hc.2.1 σ hσ
  have own (j : Fin n) (hj : j ≠ r) (g : Fin m) (hg : g ∈ bundle_of σ j) :
      v r ((bundle_of σ j).erase g) ≤ v r (bundle_of σ r) := by
    obtain ⟨τ, hτ, inc⟩ := hc.2.2 σ hσ j hj g hg
    exact ((hv r).2 _ _ inc).trans (best τ hτ)
  refine ⟨σ, ?_, ?_⟩
  · intro i
    by_cases hi : i = r
    · subst i
      exact EpistemicBridge.forward v σ r (fun j hj => own j hj.symm)
    · exact front i hi
  · intro i
    by_cases hi : i = r
    · subst i
      exact rev
    obtain ⟨Y, hYi, hYr, safe⟩ := fixed i hi
    refine ⟨Y, hYi, ?_⟩
    intro j hji g hg
    by_cases hj : j = r
    · subst j
      rw [hYr]
      exact own i hi g hg
    · exact safe j hj hji g hg
