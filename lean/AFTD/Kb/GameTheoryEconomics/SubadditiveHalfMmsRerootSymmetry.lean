import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsRerootAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare

/-!
# subadditive_half_mms_reroot_symmetry

Topic: fair_division   Node: af01da773dc2

Provenance: original. Related work: Conditional result for OP-4106 in arXiv:2612.31277 §4. It allows arbitrarily many distinct valuations under one compatible permutation symmetry per designated class. The few-agent and two-type cases in arXiv:2502.05141 use different assumptions.

Take positive n, natural m, n normalized monotone subadditive real valuations on subsets of Fin m, n maps P i from Fin m to Fin n, and n permutations π i of Fin m. For every i the class C i of goods x satisfying P i x = i has value at least maximin_share (v i) n. For all i and x in C i, every row j satisfies P j (π i x) = Equiv.swap j i (P j x). For all i and all S ⊆ C i, v i of the image of S by π i equals v i S. Then there exists an allocation σ from Fin m to Fin n giving every i value at least half of maximin_share (v i) n.
-/

theorem subadditive_half_mms_reroot_symmetry {n : ℕ} (hn : 0 < n) (m : ℕ)
    (v : Fin n → Finset (Fin m) → ℝ) (P : Fin n → Fin m → Fin n)
    (π : Fin n → Equiv.Perm (Fin m))
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hP : ∀ i, maximin_share (v i) n ≤ v i (bundle_of (P i) i))
    (hπ : ∀ i x, P i x = i → ∀ j, P j (π i x) = Equiv.swap j i (P j x))
    (hs : ∀ i S, S ⊆ bundle_of (P i) i → v i (S.image (π i)) = v i S) :
    ∃ σ : Fin m → Fin n, ∀ i, (1/2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  obtain ⟨σ,h⟩ := mms_reroot_allocation hn P π hπ
  refine ⟨σ,fun i => ?_⟩
  let B := bundle_of (P i) i
  let A := bundle_of σ i
  have he : v i (B \ A) ≤ v i A := by
    rw [← hs i _ Finset.sdiff_subset]
    exact (hv i).2.1.2 _ _ (h i)
  have hle : v i B ≤ v i (A ∪ (B \ A)) := by
    refine (hv i).2.1.2 _ _ ?_
    intro x hx
    by_cases e : x ∈ A
    · exact Finset.mem_union_left _ e
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,e⟩)
  have hh : maximin_share (v i) n ≤ v i A + v i (B \ A) :=
    (hP i).trans (hle.trans ((hv i).2.2 _ _))
  change (1/2 : ℝ) * maximin_share (v i) n ≤ v i A
  linarith
