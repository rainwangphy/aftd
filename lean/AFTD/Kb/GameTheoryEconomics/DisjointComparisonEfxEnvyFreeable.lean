import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PartialEfxLeftoverExpansion
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# disjoint_comparison_efx_envy_freeable

Topic: fair_division   Node: c3533604e166

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Completion criterion from partial_efx_leftover_expansion, including one arbitrary observer and independently scaled binary valuations for the others. Experiment 97619. Compare arXiv:2201.07419, which treats binary marginal values.

Fix a positive number n of agents with normalized monotone real valuations on m goods. Assume that for every family of pairwise disjoint bundles giving each agent strictly positive value, at most one agent strictly prefers the complement of its own bundle to its own bundle. Then there is a complete allocation that is envy-freeable by nonnegative subsidies and EFX before subsidies. Moreover for every permutation of these bundles, replacing the bundle assigned to any one agent by a copy of any original bundle with any one of its goods removed yields total value at most that of the original allocation.
-/

set_option maxHeartbeats 1500000

open Finset in
/-- Fix a positive number n of agents with normalized monotone real valuations on m goods. Assume that for every family of pairwise disjoint bundles giving each agent strictly positive value, at most one agent strictly prefers the complement of its own bundle to its own bundle. Then there is a complete allocation that is envy-freeable by nonnegative subsidies and EFX before subsidies. Moreover for every permutation of these bundles, replacing the bundle assigned to any one agent by a copy of any original bundle with any one of its goods removed yields total value at most that of the original allocation. -/
theorem disjoint_comparison_efx_envy_freeable {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (sparse : ∀ B : Fin n → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, 0 < v i (B i)) → ∀ i k, v i (B i) < v i (B i)ᶜ → v k (B k) < v k (B k)ᶜ → i = k) :
    ∃ A : Fin m → Fin n, allocation_is_envy_freeable v A ∧
      (∀ i j, ∀ g ∈ allocation_bundle A j,
        v i ((allocation_bundle A j).erase g) ≤ v i (allocation_bundle A i)) ∧
      ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), ∀ g ∈ allocation_bundle A j,
        (∑ h ∈ univ.erase i, v h (allocation_bundle A (π h))) +
          v i ((allocation_bundle A j).erase g) ≤ ∑ h, v h (allocation_bundle A h) := by
  classical
  obtain ⟨B,p,d,pn,envy,_,efx,copy,pos,_,expand⟩ := partial_efx_leftover_expansion hn v hv
  have full (g : Fin m) : ∃ i, g ∈ B i := by
    by_contra bad
    have hg : g ∈ (univ.biUnion B)ᶜ := mem_compl.mpr fun h => by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact bad ⟨i,hi⟩
    have many := expand {g} (singleton_subset_iff.mpr hg) (singleton_nonempty _)
    rw [card_singleton] at many
    obtain ⟨i,hi,k,hk,ne⟩ := one_lt_card.mp many
    have strong (b : Fin n) (x : Fin m) (hx : x ∈ ({g} : Finset (Fin m)))
        (j : Fin n) (ne : b ≠ j) (gt : v b (B b) < v b (insert x (B j))) :
        v b (B b) < v b (B b)ᶜ := by
      apply gt.trans_le
      apply (hv b).2.2
      intro z hz
      apply mem_compl.mpr
      rcases mem_insert.mp hz with e|h
      · have eq := e.trans (mem_singleton.mp hx)
        rw [eq]
        exact fun bad => mem_compl.mp hg (mem_biUnion.mpr ⟨b,mem_univ _,bad⟩)
      exact fun bad => disjoint_left.mp (d b j ne) bad h
    obtain ⟨x,hx,j,ij,gain⟩ := (mem_filter.mp hi).2.2
    obtain ⟨y,hy,l,kl,more⟩ := (mem_filter.mp hk).2.2
    exact ne (sparse B d (pos ⟨g,hg⟩) i k (strong i x hx j ij gain) (strong k y hy l kl more))
  choose A ha using full
  have eq (i) : allocation_bundle A i = B i := by
    ext g
    simp only [allocation_bundle,mem_filter,mem_univ,true_and]
    constructor
    · intro e
      exact e ▸ ha g
    · intro h
      by_contra ne
      exact disjoint_left.mp (d _ _ ne) (ha g) h
  refine ⟨A,⟨p,pn,?_⟩,?_,?_⟩
  · simpa only [eq] using envy
  · simpa only [eq] using efx
  · simpa only [eq] using copy
