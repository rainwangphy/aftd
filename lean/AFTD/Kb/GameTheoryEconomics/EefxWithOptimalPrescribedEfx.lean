import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicReservationExchange
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.EefxWithUnenviedTarget
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation

/-!
# eefx_with_optimal_prescribed_efx

Topic: fair_division   Node: 5822b1e60965

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Strengthen the prescribed share part of eefx_with_unenvied_target using the matching argument of arXiv:2405.14463 Section 3. Optimize over all forward-feasible reservations without imposing an incoming protection requirement on r.

For arbitrary monotone goods and any prescribed agent r, there is a complete EEFX allocation at factor one in which r obtains at least the full maximin share, is actually EFX against all other bundles, and receives the highest value attainable over all complete allocations requiring factor-one EEFX only of the other agents. Further, for each single deletion of any rival bundle in this allocation there is a complete allocation giving r exactly that deletion while keeping all other agents EEFX at factor one.
-/

open JointCut Finset

theorem eefx_with_optimal_prescribed_efx {n m : ℕ} (v : ProfileM n m)
    (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n) :
    ∃ σ : Fin m → Fin n, is_alpha_eefx_allocation v 1 σ ∧
      maximin_share (v r) n ≤ v r (bundle_of σ r) ∧
      (∀ j, r ≠ j → ∀ g ∈ bundle_of σ j,
        v r ((bundle_of σ j).erase g) ≤ v r (bundle_of σ r)) ∧
      (∀ τ : Fin m → Fin n, (∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of τ i)) →
        v r (bundle_of τ r) ≤ v r (bundle_of σ r)) ∧
      ∀ j, r ≠ j → ∀ g ∈ bundle_of σ j, ∃ τ : Fin m → Fin n,
        bundle_of τ r = (bundle_of σ j).erase g ∧
        ∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of τ i) := by
  classical
  let valid (τ : Fin m → Fin n) :=
    ∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of τ i)
  let key (T : Finset (Fin m)) := toLex (v r T,T.card)
  obtain ⟨ρ,w,share,_⟩ := eefx_with_unenvied_target v hv r
  have start : valid ρ := fun i _ => w i
  obtain ⟨σ,h,best⟩ := exists_max_image (univ.filter valid) (fun τ => key (bundle_of τ r))
    ⟨ρ,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  have ok := (mem_filter.mp h).2
  have top (τ : Fin m → Fin n) (t : valid τ) :
      key (bundle_of τ r) ≤ key (bundle_of σ r) := best τ (mem_filter.mpr ⟨mem_univ _,t⟩)
  have high (τ : Fin m → Fin n) (t : valid τ) :
      v r (bundle_of τ r) ≤ v r (bundle_of σ r) :=
    (Prod.Lex.toLex_le_toLex'.mp (top τ t)).1
  have move (j) (ne : r ≠ j) (g) (hg : g ∈ bundle_of σ j) :
      ∃ τ : Fin m → Fin n, bundle_of τ r = (bundle_of σ j).erase g ∧ valid τ := by
    obtain ⟨τ,t,left|right⟩ := epistemic_reservation_exchange v hv r σ ok j ne g hg
    · have out : g ∉ bundle_of σ r :=
        fun u => disjoint_left.mp ((ReserveTop.parts σ).1 _ _ ne) u hg
      have h := top τ t
      rw [left] at h
      obtain ⟨h1,h2⟩ := Prod.Lex.toLex_le_toLex'.mp h
      have le := h2 (le_antisymm h1 ((hv r).2 _ _ (subset_insert _ _)))
      exact False.elim ((card_lt_card (ssubset_insert out)).not_ge le)
    · exact ⟨τ,right,t⟩
  have actual (j) (ne : r ≠ j) (g) (hg : g ∈ bundle_of σ j) :
      v r ((bundle_of σ j).erase g) ≤ v r (bundle_of σ r) := by
    obtain ⟨τ,e,t⟩ := move j ne g hg
    rw [← e]
    exact high τ t
  refine ⟨σ,?_,share.trans (high ρ start),actual,high,move⟩
  intro i
  by_cases e : i = r
  · subst i
    exact EpistemicBridge.forward v σ r actual
  exact ok i e
