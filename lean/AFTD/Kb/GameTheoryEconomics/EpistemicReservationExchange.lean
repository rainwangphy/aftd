import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicPartialReservation
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.EefxWithUnenviedTarget
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_reservation_exchange

Topic: fair_division   Node: c8ce264e26b5

Provenance: helper lemma. OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Transfer g from j to r, temporarily unassign their two parts, then use partial reservation to recover one of these parts.

In a complete allocation of monotone goods, suppose every agent other than r holds a factor-one forward EEFX bundle. Fix a good g held by another agent j. Some complete allocation keeps every agent other than r forward eligible at factor one and gives r either the old bundle of r enlarged by g or the old bundle of j with g removed.
-/

namespace ReserveTop
open JointCut Finset
variable {n m : ℕ}

lemma parts (σ : Fin m → Fin n) : Part (bundle_of σ) := by
  constructor
  · intro i j ne
    apply disjoint_left.mpr
    intro g h k
    simp [bundle_of] at h k
    exact ne (h.symm.trans k)
  exact fun g => ⟨σ g,by simp [bundle_of]⟩

end ReserveTop
open JointCut Finset

theorem epistemic_reservation_exchange {n m : ℕ} (v : ProfileM n m)
    (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n) (σ : Fin m → Fin n)
    (ok : ∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of σ i))
    (j : Fin n) (ne : r ≠ j) (g : Fin m) (hg : g ∈ bundle_of σ j) :
    ∃ τ : Fin m → Fin n, (∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of τ i)) ∧
      (bundle_of τ r = insert g (bundle_of σ r) ∨ bundle_of τ r = (bundle_of σ j).erase g) := by
  classical
  let u := Function.update σ g r
  have h : σ g = j := by simpa [bundle_of] using hg
  have a : bundle_of u r = insert g (bundle_of σ r) := by
    ext x
    by_cases e : x = g <;> simp [bundle_of,u,Function.update_apply,e]
  have b : bundle_of u j = (bundle_of σ j).erase g := by
    ext x
    by_cases e : x = g <;> simp [bundle_of,u,Function.update_apply,e,ne]
  have rest (i : Fin n) (ni : i ∉ ({r,j} : Finset (Fin n))) :
      is_alpha_eefx_bundle (v i) n 1 (bundle_of u i) := by
    simp only [mem_insert,mem_singleton,not_or] at ni
    have eq : bundle_of u i = bundle_of σ i := by
      ext x
      by_cases e : x = g <;> simp [bundle_of,u,Function.update_apply,e,h,Ne.symm ni.1,Ne.symm ni.2]
    rw [eq]
    exact ok i ni.1
  obtain ⟨t,ht,τ,eq,w⟩ :=
    epistemic_partial_reservation v hv r _ (ReserveTop.parts u) {r,j} (by simp) rest
  refine ⟨τ,w,?_⟩
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact Or.inl (eq.trans a)
  · exact Or.inr (eq.trans b)
