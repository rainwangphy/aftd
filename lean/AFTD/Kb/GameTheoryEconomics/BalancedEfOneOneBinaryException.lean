import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryReserve
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents

/-!
# balanced_ef_one_one_binary_exception

Topic: fair_division   Node: 700ddd8008b4

Provenance: original. Related work: IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 Theorems 2–3, §7. Compare Fair Division with a Secretive Agent, arXiv:1811.10859 §5.1. For balanced_ef_one_one_arbitrary_valuations_exists. Apply balanced_binary_reserve. The exceptional observer takes its favorite among the fixed rival signals, then permute the slots as in balanced_ef_one_one_nested_exception.

For n agents with arbitrary real bundle valuations, suppose all agents other than a designated s take values in two specified ordered levels for that agent (the levels can coincide). Then a complete allocation exists with bundle sizes differing by at most one and two fixed deletion sets X and Y of at most one item apiece within each bundle. For all i,j, agent i weakly prefers its own bundle after its X deletion to the j bundle after its Y deletion.
-/

theorem balanced_ef_one_one_binary_exception {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (s : Fin n) (l h : Fin n → ℝ)
    (binary : ∀ i, i ≠ s → l i ≤ h i ∧ ∀ X, v i X = l i ∨ v i X = h i) :
    ∃ (σ : Fin m → Fin n) (X Y : Fin n → Finset (Fin m)),
      (∀ a b, (bundle_of σ a).card ≤ (bundle_of σ b).card + 1) ∧
      (∀ i, X i ⊆ bundle_of σ i ∧ (X i).card ≤ 1) ∧
      (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) ∧
      ∀ i j, v i (bundle_of σ j \ Y j) ≤ v i (bundle_of σ i \ X i) := by
  classical
  let p : Fin n → Finset (Fin m) → Prop := fun i C => v i C = h i
  obtain ⟨σ, Y, hbal, hYsub, hres⟩ := balanced_binary_reserve s p
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨s, Finset.mem_univ s⟩
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j => v s (bundle_of σ j \ Y j)) hne
  obtain ⟨e, hes, hrest⟩ := hres z
  let σ' : Fin m → Fin n := fun g => e.symm (σ g)
  let Y' : Fin n → Finset (Fin m) := fun i => Y (e i)
  let X : Fin n → Finset (Fin m) := fun i =>
    if h : i = s then Y (e s) else Classical.choose (hrest i h)
  refine ⟨σ', X, Y', ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [bundle_of_permute_agents σ e a, bundle_of_permute_agents σ e b]
    exact hbal (e a) (e b)
  · intro i
    by_cases hi : i = s
    · rw [hi]
      have hX : X s = Y (e s) := by simp [X]
      rw [bundle_of_permute_agents σ e s, hX]
      exact hYsub (e s)
    · have hX : X i = Classical.choose (hrest i hi) := by simp [X, hi]
      have hsp := Classical.choose_spec (hrest i hi)
      rw [bundle_of_permute_agents σ e i, hX]
      exact ⟨hsp.1, hsp.2.1⟩
  · intro j
    have hYj : Y' j = Y (e j) := rfl
    rw [hYj, bundle_of_permute_agents σ e j]
    exact hYsub (e j)
  · intro i j
    have hbj : bundle_of σ' j = bundle_of σ (e j) := bundle_of_permute_agents σ e j
    have hbi : bundle_of σ' i = bundle_of σ (e i) := bundle_of_permute_agents σ e i
    rw [hbj, hbi]
    dsimp [Y']
    by_cases hi : i = s
    · rw [hi]
      have hX : X s = Y (e s) := by simp [X]
      rw [hX, hes]
      exact hz (e j) (Finset.mem_univ _)
    · have hX : X i = Classical.choose (hrest i hi) := by simp [X, hi]
      have hsp := Classical.choose_spec (hrest i hi)
      rw [hX]
      have himp : ∀ k, p i (bundle_of σ k \ Y k) →
        p i (bundle_of σ (e i) \ Classical.choose (hrest i hi)) := hsp.2.2
      rcases (binary i hi).2 (bundle_of σ (e j) \ Y (e j)) with hq | hq
      · rw [hq]
        rcases (binary i hi).2 (bundle_of σ (e i) \ Classical.choose (hrest i hi)) with hr | hr
        · rw [hr]
        · rw [hr]; exact (binary i hi).1
      · rw [hq]
        have hp : p i (bundle_of σ (e j) \ Y (e j)) := hq
        have hri := himp (e j) hp
        rw [hri]
