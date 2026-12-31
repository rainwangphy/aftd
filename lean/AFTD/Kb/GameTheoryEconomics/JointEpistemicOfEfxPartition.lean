import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation

/-!
# joint_epistemic_of_efx_partition

Topic: fair_division   Node: c2c0413eff58

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Direct consequence of the definitions.

A complete disjoint EFX partition for bundle valuations gives an allocation that satisfies both EEFX and reverse epistemic EFX, with all goods eligible for deletion.
-/

namespace EpistemicBridge
open Finset

theorem realize {n m : ℕ} (X : Fin n → Finset (Fin m))
    (dis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (full : ∀ g, ∃ i, g ∈ X i) :
    ∃ σ : Fin m → Fin n, ∀ i, bundle_of σ i = X i := by
  choose σ hs using full
  refine ⟨σ, ?_⟩
  intro i
  ext g
  simp only [bundle_of, mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl
    exact hs g
  · intro hg
    by_contra ne
    exact disjoint_left.mp (dis _ _ ne) (hs g) hg

theorem forward {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Fin m → Fin n) (r : Fin n)
    (fair : ∀ j, r ≠ j → ∀ g ∈ bundle_of σ j,
      v r ((bundle_of σ j).erase g) ≤ v r (bundle_of σ r)) :
    is_alpha_eefx_bundle (v r) n 1 (bundle_of σ r) := by
  classical
  let e : Fin (n-1) ≃ {j : Fin n // j ≠ r} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun j => j=r),
      Fintype.card_subtype_eq, Fintype.card_fin])
  refine ⟨fun j => bundle_of σ (e j).val, ?_, ?_, ?_⟩
  · intro p q ne
    refine disjoint_left.mpr ?_
    intro g hp hq
    have eq := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
    exact ne (e.injective (Subtype.ext eq))
  · ext g
    constructor
    · intro h
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp h
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hr
      exact (e p).property ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hr).2)
    · intro h
      have ne : σ g ≠ r := fun eq => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _, eq⟩)
      refine mem_biUnion.mpr ⟨e.symm ⟨σ g, ne⟩, mem_univ _, ?_⟩
      simp [bundle_of]
  · intro p g hg
    rw [one_mul]
    exact fair _ (e p).property.symm g hg

end EpistemicBridge

theorem joint_epistemic_of_efx_partition {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (X : Fin n → Finset (Fin m))
    (dis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (full : ∀ g, ∃ i, g ∈ X i)
    (fair : ∀ i j, i ≠ j → ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i)) :
    ∃ σ : Fin m → Fin n, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ := by
  obtain ⟨σ, hs⟩ := EpistemicBridge.realize X dis full
  have fair' (i j) (ne : i ≠ j) :
      ∀ g ∈ bundle_of σ j, v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i) := by
    rw [hs, hs]
    exact fair i j ne
  exact ⟨σ, fun i => EpistemicBridge.forward v σ i (fair' i),
    fun r => ⟨σ, rfl, fun i ne => fair' i r ne⟩⟩
