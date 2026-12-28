import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve
import AFTD.Kb.GameTheoryEconomics.BalancedTernaryReserve
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutGap

/-!
# balanced_ef_one_one_ternary_exception

Topic: fair_division   Node: 7ff51de1cd40

Provenance: original. Related work: OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the two-minimum, marked-tight-set argument in the campaign notes marked.md on the first saturated family of cuts. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

For natural numbers n,m take distinct agents s,t in Fin n and arbitrary, possibly nonadditive and nonmonotone set functions v_i from all finite subsets of Fin m to the reals. Suppose there exist reals l ≤ u ≤ w such that for every bundle X, v_t(X) equals l, u or w. Suppose for every i different from s and t there exist reals l ≤ u depending on i such that for every bundle X, v_i(X) equals l or u. There is no restriction on v_s. Then there exist an allocation σ from Fin m to Fin n and fixed families of deletion sets X_i and Y_i with the following properties. Writing B_i = bundle_of σ i, |B_i| ≤ |B_j|+1 for all i,j. For each i, X_i and Y_i are subsets of B_i, |X_i| ≤ 1 and |Y_i| ≤ 1. For all i,j one has v_i(B_j minus Y_j) ≤ v_i(B_i minus X_i). Each deletion is fixed for all comparisons.
-/

open Finset BDel

theorem balanced_ef_one_one_ternary_exception {n m : ℕ} (s t : Fin n) (st : s ≠ t)
    (v : Fin n → Finset (Fin m) → ℝ)
    (three : ∃ l u w : ℝ, l ≤ u ∧ u ≤ w ∧ ∀ X, v t X = l ∨ v t X = u ∨ v t X = w)
    (two : ∀ i, i ≠ s → i ≠ t → ∃ l u : ℝ, l ≤ u ∧ ∀ X, v i X = l ∨ v i X = u) :
    ∃ (σ : Fin m → Fin n) (X Y : Fin n → Finset (Fin m)),
      (∀ i j : Fin n, (bundle_of σ i).card ≤ (bundle_of σ j).card + 1) ∧
      (∀ i, X i ⊆ bundle_of σ i ∧ Y i ⊆ bundle_of σ i ∧ (X i).card ≤ 1 ∧ (Y i).card ≤ 1) ∧
      ∀ i j, v i (bundle_of σ j \ Y j) ≤ v i (bundle_of σ i \ X i) := by
  classical
  obtain ⟨ρ,B,bal,hB,res⟩ := balanced_ternary_reserve s t st v three two
  obtain ⟨a,_,mx⟩ := exists_max_image univ (fun i => v s (B i)) ⟨s,mem_univ _⟩
  obtain ⟨π,eq,rest⟩ := res a
  let σ (x : Fin m) := π.symm (ρ x)
  have cell (i) : bundle_of σ i = bundle_of ρ (π i) := bundle_of_permute_agents ρ π i
  have pick (i) : ∃ X, near (bundle_of σ i) X ∧ ∀ j, v i (B (π j)) ≤ v i X := by
    rw [cell]
    by_cases h : i = s
    · subst i
      rw [eq]
      exact ⟨B a,hB a,fun j => mx _ (mem_univ _)⟩
    obtain ⟨X,hx,w⟩ := rest i h
    exact ⟨X,hx,fun _ => w _⟩
  choose A sub enough using pick
  have rsub (i) : near (bundle_of σ i) (B (π i)) := by rw [cell]; exact hB _
  refine ⟨σ,fun i => bundle_of σ i \ A i,fun i => bundle_of σ i \ B (π i),?_,?_,?_⟩
  · intro i j
    rw [cell,cell]
    exact bal _ _
  · exact fun i => ⟨sdiff_subset,sdiff_subset,(sub i).2,(rsub i).2⟩
  intro i j
  rw [Finset.sdiff_sdiff_eq_self (rsub j).1,Finset.sdiff_sdiff_eq_self (sub i).1]
  exact enough i j
