import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicTwoObserversNoCommonBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_three_options_conflict

Topic: fair_division   Node: 4a062670655e

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For some three normalized monotone valuations on six goods there is no list of three bundles, even allowing overlaps, such that each listed bundle can be assigned to zero with both other agents covering its deletions and, after excluding any list position, each other agent has an individually forward feasible bundle among the two remaining positions.
-/

open Finset

theorem epistemic_three_options_conflict :
    ∃ v : Fin 3 → Finset (Fin 6) → ℝ, (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
    ¬ ∃ B : Fin 3 → Finset (Fin 6),
      (∀ j, ∃ σ : Fin 6 → Fin 3, bundle_of σ 0 = B j ∧
        ∀ i, i ≠ 0 → ∀ g ∈ B j, v i ((B j).erase g) ≤ v i (bundle_of σ i)) ∧
      (∀ j, ∀ i, i ≠ 0 → ∃ t, t ≠ j ∧ is_alpha_eefx_bundle (v i) 3 1 (B t)) := by
  obtain ⟨v,h,bad⟩ := epistemic_two_observers_no_common_bundle
  refine ⟨v,h,?_⟩
  rintro ⟨B,pay,choice⟩
  have clash (j) (u : is_alpha_eefx_bundle (v 1) 3 1 (B j))
      (w : is_alpha_eefx_bundle (v 2) 3 1 (B j)) : False := by
    obtain ⟨σ,e,hp⟩ := pay j
    apply bad
    refine ⟨σ,?_,?_⟩
    · rw [e]
      intro i ne
      fin_cases i
      · exact (ne rfl).elim
      · exact u
      · exact w
    · rw [e]
      exact hp
  obtain ⟨x,_,ux⟩ := choice 0 1 (by decide)
  obtain ⟨y,yx,uy⟩ := choice x 1 (by decide)
  obtain ⟨z,_,wz⟩ := choice 0 2 (by decide)
  obtain ⟨t,tz,wt⟩ := choice z 2 (by decide)
  have xz : x ≠ z := fun e => clash x ux (e.symm ▸ wz)
  have yz : y ≠ z := fun e => clash y uy (e.symm ▸ wz)
  have xt : x ≠ t := fun e => clash x ux (e.symm ▸ wt)
  have yt : y ≠ t := fun e => clash y uy (e.symm ▸ wt)
  omega
