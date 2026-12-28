import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedNestedReserve

/-!
# balanced_ef_one_one_nested_exception

Topic: fair_division   Node: d0abe13a3c76

Provenance: helper lemma. IN-3145, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. The paper handles identical valuations and prime powers. Compare the secretive agent setting in arXiv:1811.10859. Uses the boundary and balanced exchange in balanced_ef_one_one_binary.

There are n agents, m items and arbitrary real valuations of item subsets. Designate an exceptional agent s. Give each agent a low and a high level. For all agents other than s the low level is at most the high level and all values belong to these two levels. Assume that whenever i and j are nonexceptional with i ≤ j, every bundle at the high level of i is at the high level of j. There exists a complete allocation with bundle sizes differing by at most one and two fixed subsets X and Y of at most one item apiece in each bundle. For every i and j, i values its own bundle after deleting its X at least as much as the bundle of j after deleting the Y of j.
-/

theorem balanced_ef_one_one_nested_exception {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (s : Fin n) (l h : Fin n → ℝ)
    (binary : ∀ i, i ≠ s → l i ≤ h i ∧ ∀ X, v i X = l i ∨ v i X = h i)
    (nested : ∀ i, i ≠ s → ∀ j, j ≠ s → i ≤ j → ∀ X, v i X = h i → v j X = h j) :
    ∃ (σ : Fin m → Fin n) (X Y : Fin n → Finset (Fin m)),
      (∀ a b, (bundle_of σ a).card ≤ (bundle_of σ b).card + 1) ∧
      (∀ i, X i ⊆ bundle_of σ i ∧ (X i).card ≤ 1) ∧
      (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) ∧
      ∀ i j, v i (bundle_of σ j \ Y j) ≤ v i (bundle_of σ i \ X i) := by
  classical
  have hn : 0 < n := s.pos
  let I := (Finset.univ : Finset (Fin n)).erase s
  let p : Fin n → Finset (Fin m) → Prop := fun i X => v i X = h i
  have h_nest : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → ∀ X, p i X → p j X := by
    intro i hi j hj hij X hX
    rw [Finset.mem_erase] at hi hj
    exact nested i hi.1 j hj.1 hij X hX
  obtain ⟨σ₀, Y₀, bal₀, Y₀_sub, reserve⟩ := balanced_nested_reserve hn I p h_nest
  have h_nonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨s, Finset.mem_univ s⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (fun k => v s (bundle_of σ₀ k \ Y₀ k)) h_nonempty
  have hz_max : ∀ k : Fin n, v s (bundle_of σ₀ k \ Y₀ k) ≤ v s (bundle_of σ₀ z \ Y₀ z) :=
    fun k => hz k (Finset.mem_univ k)
  let L : Finset (Fin n) := {z}
  have hL : L.card + I.card ≤ n := by
    have hI : I.card = n - 1 := by simp [I, Finset.card_erase_of_mem (Finset.mem_univ s)]
    have hLcard : L.card = 1 := Finset.card_singleton z
    omega
  obtain ⟨e, he⟩ := reserve L hL
  have hes : e s = z := by
    by_contra hne
    obtain ⟨i, hi⟩ := e.surjective z
    have his : i ≠ s := by
      rintro rfl
      exact hne hi
    have hiI : i ∈ I := by
      rw [Finset.mem_erase]
      exact ⟨his, Finset.mem_univ i⟩
    have hei : e i ∉ L := (he i hiI).1
    rw [Finset.mem_singleton] at hei
    exact hei hi
  let σ : Fin m → Fin n := fun g => e.symm (σ₀ g)
  have h_bundle : ∀ i, bundle_of σ i = bundle_of σ₀ (e i) := bundle_of_permute_agents σ₀ e
  have bal : ∀ a b, (bundle_of σ a).card ≤ (bundle_of σ b).card + 1 := by
    intro a b
    rw [h_bundle a, h_bundle b]
    exact bal₀ (e a) (e b)
  let Y : Fin n → Finset (Fin m) := fun j => Y₀ (e j)
  have hY_sub : ∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1 := by
    intro j
    rw [h_bundle j]
    exact Y₀_sub (e j)
  have hX_other : ∀ i (hi : i ≠ s), ∃ X ⊆ bundle_of σ₀ (e i), X.card ≤ 1 ∧
      ∀ j, p i (bundle_of σ₀ j \ Y₀ j) → p i (bundle_of σ₀ (e i) \ X) := by
    intro i hi
    have hiI : i ∈ I := by
      rw [Finset.mem_erase]
      exact ⟨hi, Finset.mem_univ i⟩
    exact (he i hiI).2
  let X : Fin n → Finset (Fin m) := fun i =>
    if hi : i = s then Y₀ z
    else (hX_other i hi).choose
  have hXs : X s = Y₀ z := by simp [X]
  have hXo : ∀ i (hi : i ≠ s), X i = (hX_other i hi).choose := by
    intro i hi
    simp [X, hi]
  have hX_sub : ∀ i, X i ⊆ bundle_of σ i ∧ (X i).card ≤ 1 := by
    intro i
    rw [h_bundle i]
    by_cases hi : i = s
    · rw [hi, hXs, hes]
      exact Y₀_sub z
    · rw [hXo i hi]
      exact ⟨(hX_other i hi).choose_spec.1, (hX_other i hi).choose_spec.2.1⟩
  refine ⟨σ, X, Y, bal, hX_sub, hY_sub, ?_⟩
  intro i j
  by_cases hi : i = s
  · rw [hi]
    have h_left : bundle_of σ j \ Y j = bundle_of σ₀ (e j) \ Y₀ (e j) := by
      rw [h_bundle j]
    have h_right : bundle_of σ s \ X s = bundle_of σ₀ z \ Y₀ z := by
      rw [h_bundle s, hes, hXs]
    rw [h_left, h_right]
    exact hz_max (e j)
  · have h_p : ∀ k, p i (bundle_of σ₀ k \ Y₀ k) → p i (bundle_of σ i \ X i) := by
      intro k hk
      rw [h_bundle i, hXo i hi]
      exact (hX_other i hi).choose_spec.2.2 k hk
    have h_left : bundle_of σ j \ Y j = bundle_of σ₀ (e j) \ Y₀ (e j) := by
      rw [h_bundle j]
    obtain ⟨hle, hval⟩ := binary i hi
    rcases hval (bundle_of σ j \ Y j) with hj_l | hj_h
    · rcases hval (bundle_of σ i \ X i) with hi_l | hi_h
      · rw [hj_l, hi_l]
      · rw [hj_l, hi_h]
        exact hle
    · have hp_j : p i (bundle_of σ₀ (e j) \ Y₀ (e j)) := by
        change v i (bundle_of σ₀ (e j) \ Y₀ (e j)) = h i
        rw [← h_left]
        exact hj_h
      have hp_i : p i (bundle_of σ i \ X i) := h_p (e j) hp_j
      have hi_h : v i (bundle_of σ i \ X i) = h i := hp_i
      rw [hj_h, hi_h]
