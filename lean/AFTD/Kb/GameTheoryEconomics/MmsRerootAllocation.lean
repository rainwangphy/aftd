import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBasinChoice
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsReroot

/-!
# mms_reroot_allocation

Topic: fair_division   Node: 7b53f4d57948

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For positive n, label each item by an n-tuple. If on class i of row i a permutation of items implements the rowwise swaps of j and i, there is a complete allocation sending the image of every omitted item in that class to i.
-/

theorem mms_reroot_allocation {m n : ℕ} (hn : 0 < n) (P : Fin n → Fin m → Fin n)
    (π : Fin n → Equiv.Perm (Fin m))
    (hπ : ∀ i x, P i x = i → ∀ j, P j (π i x) = Equiv.swap j i (P j x)) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (bundle_of (P i) i \ bundle_of σ i).image (π i) ⊆ bundle_of σ i := by
  obtain ⟨G,hg⟩ := mms_basin_choice hn
  let σ := fun x => G (fun i => P i x)
  refine ⟨σ,fun i y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
  have he : P i x = i := (Finset.mem_filter.mp h1).2
  rcases hg (fun j => P j x) i he with hw | hw
  · exact (h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)).elim
  · have e : (fun j => P j (π i x)) = mms_reroot i (fun j => P j x) := funext (hπ i x he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show σ (π i x) = i from by
      dsimp [σ]
      rw [e]
      exact hw⟩
