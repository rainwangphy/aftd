import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanOneForwardAugmentProperty
import AFTD.Kb.Tcs.RecamanShortestBandOneHallProperty
import AFTD.Kb.Tcs.FiniteHallDeficiencySaturatesPriorMatching
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# recaman_one_forward_implies_band_hall

Topic: combinatorics   Node: 4864287517a8

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

If every prior matching can be augmented using at most one forward-time owner transition, the shortest-window one-band matching condition follows.
-/

open Classical

theorem recaman_one_forward_implies_band_hall_matching_on_prev
    {N : ℕ} (hN : 1 ≤ N) (prev : Finset (Fin N)) (T : Fin N → Finset (Fin N))
    (h_hall : ∀ S' ⊆ prev, S'.card ≤ (S'.biUnion T).card) :
    ∃ f : Fin N → Fin N, (∀ i ∈ prev, f i ∈ T i) ∧ Set.InjOn f ↑prev := by
  let T' : {i // i ∈ prev} → Finset (Fin N) := fun ⟨i, _⟩ => T i
  have h_hall' : ∀ s' : Finset {i // i ∈ prev}, s'.card ≤ (s'.biUnion T').card := by
    intro s'
    have hsub : s'.image Subtype.val ⊆ prev := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have h1 := h_hall (s'.image Subtype.val) hsub
    have h2 : (s'.image Subtype.val).card = s'.card :=
      Finset.card_image_of_injective s' Subtype.val_injective
    have h3 : (s'.image Subtype.val).biUnion T = s'.biUnion T' := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_image, T']
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, he⟩
        exact ⟨y, hy, he⟩
      · rintro ⟨y, hy, he⟩
        exact ⟨y.val, ⟨y, hy, rfl⟩, he⟩
    rw [h2] at h1
    rw [h3] at h1
    exact h1
  obtain ⟨g, hginj, hgmem⟩ := Finset.all_card_le_biUnion_card_iff_exists_injective T' |>.mp h_hall'
  have default_fin : Fin N := ⟨0, hN⟩
  let f : Fin N → Fin N := fun i =>
    if hi : i ∈ prev then g ⟨i, hi⟩ else default_fin
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    dsimp [f]
    rw [dif_pos hi]
    exact hgmem ⟨i, hi⟩
  · intro x hx y hy hxy
    have hx' : x ∈ prev := Finset.mem_coe.mp hx
    have hy' : y ∈ prev := Finset.mem_coe.mp hy
    dsimp [f] at hxy
    rw [dif_pos hx', dif_pos hy'] at hxy
    have := hginj hxy
    exact Subtype.ext_iff.mp this

theorem recaman_one_forward_implies_band_hall_find_minimal_deficient
    {N : ℕ} (W : Finset (Fin N)) (defect : Finset (Fin N) → Prop)
    (h_empty : ¬ defect ∅)
    (h_def_ex : ∃ S ⊆ W, defect S) :
    ∃ (t : Fin N) (prev : Finset (Fin N)) (S : Finset (Fin N)),
      t ∈ W ∧
      t ∈ S ∧
      prev = W.filter (fun i => i < t) ∧
      t ∉ prev ∧
      S ⊆ insert t prev ∧
      defect S ∧
      (∀ S' ⊆ prev, ¬ defect S') := by
  let P : ℕ → Prop := fun k => ∃ (S : Finset (Fin N)), S ⊆ W.filter (fun (i : Fin N) => (i : ℕ) < k) ∧ defect S
  have hPN : P N := by
    obtain ⟨S, hSW, hdef⟩ := h_def_ex
    refine ⟨S, ?_, hdef⟩
    intro x hx
    rw [Finset.mem_filter]
    exact ⟨hSW hx, x.isLt⟩
  let k := Nat.find (⟨N, hPN⟩ : ∃ n, P n)
  have hk : P k := Nat.find_spec (⟨N, hPN⟩ : ∃ n, P n)
  have hk_pos : 0 < k := by
    by_contra! h0
    have hk0 : k = 0 := by omega
    obtain ⟨S, hS, hdef⟩ := hk
    rw [hk0] at hS
    have hemp : W.filter (fun (i : Fin N) => (i : ℕ) < 0) = ∅ := by
      ext x; simp
    rw [hemp, Finset.subset_empty] at hS
    subst hS
    exact h_empty hdef
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk_pos)
  have h_not_m : ¬ P m := by
    have hlt : m < k := by omega
    exact Nat.find_min (⟨N, hPN⟩ : ∃ n, P n) hlt
  obtain ⟨S, hS, hdefS⟩ := hk
  rw [hm] at hS
  have h_not_sub : ¬ S ⊆ W.filter (fun (i : Fin N) => (i : ℕ) < m) := by
    intro hsub
    exact h_not_m ⟨S, hsub, hdefS⟩
  have hex_t : ∃ t ∈ S, ¬ ((t : ℕ) < m) := by
    by_contra! h
    apply h_not_sub
    intro x hx
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp (hS hx)).1, h x hx⟩
  obtain ⟨t, htS, hnt⟩ := hex_t
  have ht_val : (t : ℕ) = m := by
    have htW : t ∈ W.filter (fun (i : Fin N) => (i : ℕ) < m + 1) := hS htS
    rw [Finset.mem_filter] at htW
    omega
  let prev := W.filter (fun i => i < t)
  have h_prev_eq : prev = W.filter (fun (i : Fin N) => (i : ℕ) < m) := by
    ext x
    simp only [prev, Finset.mem_filter, Fin.lt_def, ht_val]
  refine ⟨t, prev, S, ?_, htS, rfl, ?_, ?_, hdefS, ?_⟩
  · have := hS htS
    rw [Finset.mem_filter] at this
    exact this.1
  · simp [prev]
  · intro x hx
    have hxW : x ∈ W := (Finset.mem_filter.mp (hS hx)).1
    have hx_lt : (x : ℕ) < m + 1 := (Finset.mem_filter.mp (hS hx)).2
    by_cases h : x = t
    · rw [h]
      exact Finset.mem_insert_self t _
    · apply Finset.mem_insert_of_mem
      rw [h_prev_eq, Finset.mem_filter]
      refine ⟨hxW, ?_⟩
      have : (x : ℕ) ≠ (t : ℕ) := by
        intro heq
        exact h (Fin.ext heq)
      omega
  · intro S' hS'
    rw [h_prev_eq] at hS'
    intro hdef'
    exact h_not_m ⟨S', hS', hdef'⟩

theorem recaman_one_forward_implies_band_hall (h : recaman_one_forward_augment_property) : recaman_shortest_band_one_hall_property := by
  intro N hN u h0 hu S hS
  by_contra! hdef_S
  let eligible := fun i j =>
    j ∈ finite_walk_down_steps u ∧
      j < i ∧ |u j.castSucc - u i.castSucc| ≤ 1 ∧ ∀ (s : Fin (N + 1)), finite_walk_witness u s i → s ≤ j.castSucc
  let T := fun i => {j ∈ finite_walk_down_steps u |
    j < i ∧ |u j.castSucc - u i.castSucc| ≤ 1 ∧ ∀ (s : Fin (N + 1)), finite_walk_witness u s i → s ≤ j.castSucc}
  have h_mem_T : ∀ i j, j ∈ T i ↔ eligible i j := by
    intro i j
    simp only [T, eligible, Finset.mem_filter]
  have h_sets_eq : ∀ S' : Finset (Fin N),
      {j ∈ finite_walk_down_steps u |
        ∃ t ∈ S',
          j < t ∧
            |u j.castSucc - u t.castSucc| ≤ 1 ∧
              ∀ (s : Fin (N + 1)), finite_walk_witness u s t → s ≤ j.castSucc} =
      S'.biUnion T := by
    intro S'
    ext j
    simp only [Finset.mem_filter, Finset.mem_biUnion, T]
    constructor
    · rintro ⟨hj, t, ht, hjt, hu_step, hs⟩
      exact ⟨t, ht, hj, hjt, hu_step, hs⟩
    · rintro ⟨t, ht, hj, hjt, hu_step, hs⟩
      exact ⟨hj, t, ht, hjt, hu_step, hs⟩
  have h_filter_eq : ∀ S' : Finset (Fin N),
      S'.biUnion T = Finset.univ.filter (fun j => ∃ i ∈ S', eligible i j) := by
    intro S'
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, h_mem_T]
  let defect := fun S' : Finset (Fin N) => (S'.biUnion T).card < S'.card
  have h_empty : ¬ defect ∅ := by
    intro hd
    dsimp [defect] at hd
    omega
  have h_def_ex : ∃ S' ⊆ finite_walk_witnessed_up_steps u, defect S' := by
    refine ⟨S, hS, ?_⟩
    dsimp [defect]
    rw [← h_sets_eq]
    exact hdef_S
  obtain ⟨t, prev, S_min, htW, htS, hprev, ht_prev, hS_prev, hdef_min, h_not_def⟩ :=
    recaman_one_forward_implies_band_hall_find_minimal_deficient (finite_walk_witnessed_up_steps u) defect h_empty h_def_ex
  have hprev_def : prev = {i ∈ finite_walk_witnessed_up_steps u | i < t} := hprev
  have h_hall : ∀ S' ⊆ prev, S'.card ≤ (S'.biUnion T).card := by
    intro S' hS'
    have := h_not_def S' hS'
    dsimp [defect] at this
    omega
  obtain ⟨f, hmatch_T, hinj⟩ := recaman_one_forward_implies_band_hall_matching_on_prev hN prev T h_hall
  have hmatch : ∀ i ∈ prev, eligible i (f i) := by
    intro i hi
    exact (h_mem_T i (f i)).mp (hmatch_T i hi)
  have hsmall : (Finset.univ.filter (fun j => ∃ i ∈ S_min, eligible i j)).card < S_min.card := by
    rw [← h_filter_eq S_min]
    exact hdef_min
  have hsat : ∀ i ∈ S_min, ∀ j, eligible i j → ∃ v ∈ S_min, v ≠ t ∧ f v = j := by
    have H := @finite_hall_deficiency_saturates_prior_matching (Fin N) (Fin N) _ _ _ prev S_min t f eligible ht_prev htS hS_prev hinj hmatch
    apply H
    have heq : (@Finset.filter (Fin N) (fun j => ∃ i ∈ S_min, eligible i j)
        (fun a => @Finset.decidableExistsAndFinsetCoe (Fin N) S_min (fun i => eligible i a) (fun _ => Classical.propDecidable _)) Finset.univ) =
        (@Finset.filter (Fin N) (fun j => ∃ i ∈ S_min, eligible i j) _ Finset.univ) :=
      @Finset.filter_congr_decidable (Fin N) Finset.univ (fun j => ∃ i ∈ S_min, eligible i j) _ _
    rw [heq]
    exact hsmall
  have hS1_sub : S_min.erase t ⊆ prev := by
    intro x hx
    have hxS : x ∈ S_min := Finset.mem_of_mem_erase hx
    have hx_ne : x ≠ t := Finset.ne_of_mem_erase hx
    have := hS_prev hxS
    cases Finset.mem_insert.mp this with
    | inl h => contradiction
    | inr h => exact h
  have hS0_cond : ∀ i ∈ S_min, ∀ v ∈ prev, eligible i (f v) → (v < i → v ∈ S_min) ∧ (i < v → v ∈ S_min.erase t) := by
    intro i hi v hv helig
    obtain ⟨v', hv'S, hv't, hfv'⟩ := hsat i hi (f v) helig
    have hv'prev : v' ∈ prev := by
      have := hS_prev hv'S
      cases Finset.mem_insert.mp this with
      | inl h => exact False.elim (hv't h)
      | inr h => exact h
    have heq : v' = v := hinj hv'prev hv hfv'
    subst heq
    refine ⟨fun _ => hv'S, fun _ => Finset.mem_erase.mpr ⟨hv't, hv'S⟩⟩
  have hS1_cond : ∀ i ∈ S_min.erase t, ∀ v ∈ prev, v < i → eligible i (f v) → v ∈ S_min.erase t := by
    intro i hi v hv _ helig
    have hiS : i ∈ S_min := Finset.mem_of_mem_erase hi
    obtain ⟨v', hv'S, hv't, hfv'⟩ := hsat i hiS (f v) helig
    have hv'prev : v' ∈ prev := by
      have := hS_prev hv'S
      cases Finset.mem_insert.mp this with
      | inl h => exact False.elim (hv't h)
      | inr h => exact h
    have heq : v' = v := hinj hv'prev hv hfv'
    subst heq
    exact Finset.mem_erase.mpr ⟨hv't, hv'S⟩
  have h_aug := h N u h0 hu t htW
  subst hprev_def
  obtain ⟨i, hi, j, helig, hnot⟩ := h_aug f hmatch hinj S_min (S_min.erase t) htS hS_prev hS1_sub hS0_cond hS1_cond
  have hiS : i ∈ S_min := by
    cases Finset.mem_union.mp hi with
    | inl h => exact h
    | inr h => exact Finset.mem_of_mem_erase h
  obtain ⟨v', hv'S, hv't, hfv'⟩ := hsat i hiS j helig
  have hv'prev : v' ∈ {i ∈ finite_walk_witnessed_up_steps u | i < t} := by
    have := hS_prev hv'S
    cases Finset.mem_insert.mp this with
    | inl h => exact False.elim (hv't h)
    | inr h => exact h
  exact hnot v' hv'prev hfv'
