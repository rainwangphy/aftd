import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneTriplesOfSingleBad

/-!
# balanced_ef_one_one_of_single_bad_core

Topic: fair_division   Node: ec18955f4f24

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. Extending balanced_pair_single_bad from two to three retained points would suffice for four-item bundles via the sorted degree argument. See proposals.md and experiment 89978. Matching step for arbitrary retained sizes. Use the Hall proof pattern from balanced_ef_one_one_triples_of_single_bad on sets, with no permutation representation needed.

Take n positive, k natural, (k+1)n items and arbitrary valuations on sets. Suppose there are disjoint k-item cores indexed by the agents such that one has every unused point safe and each has at most one unsafe unused point. Safety means that every observer can find a k-subset of the extension worth at most their own core. Then the same valuations admit a complete EF[1,1] allocation of k+1 items to each agent.
-/

theorem balanced_ef_one_one_of_single_bad_core (n k : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin ((k+1)*n)) → ℝ)
    (C : Fin n → Finset (Fin ((k+1)*n)))
    (cards : ∀ i, (C i).card = k)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (one : ∃ j, ∀ d, (∀ i, d ∉ C i) → ∀ i, ∃ Y ⊆ insert d (C j),
          Y.card = k ∧ v i Y ≤ v i (C i))
    (few : ∀ j d e, (∀ i, d ∉ C i) → (∀ i, e ∉ C i) →
          (∃ i, ∀ Y ⊆ insert d (C j), Y.card = k → v i (C i) < v i Y) →
          (∃ i, ∀ Y ⊆ insert e (C j), Y.card = k → v i (C i) < v i Y) → d = e) :
    ∃ σ : Fin ((k+1)*n) → Fin n,
      (∀ i, (bundle_of σ i).card = k+1) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  classical
  let U : Finset (Fin ((k+1)*n)) := (Finset.univ : Finset (Fin ((k+1)*n))) \ Finset.univ.biUnion C
  have h_core : (Finset.univ.biUnion C).card = n * k := by
    rw [Finset.card_biUnion]
    · simp [cards]
    · intro x _ y _ hxy; exact sep x y hxy
  have h_sub : Finset.univ.biUnion C ⊆ (Finset.univ : Finset (Fin ((k+1)*n))) := Finset.subset_univ _
  have hU : U.card = n := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset h_sub, Finset.card_univ, Fintype.card_fin, h_core]
    have : (k + 1) * n = n * k + n := by ring
    omega
  let e : Fin n ≃ U := (Finset.orderIsoOfFin U hU).toEquiv
  have he_not_mem (d : Fin n) (i : Fin n) : (e d).1 ∉ C i := by
    intro hi
    have hd : (e d).1 ∈ U := (e d).2
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hd
    exact hd.2 ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨j₀, hj₀⟩ := one
  let D : Fin n → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun d => ∀ i, ∃ Y ⊆ insert (e d).1 (C j), Y.card = k ∧ v i Y ≤ v i (C i))
  have h_j₀ : D j₀ = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro d
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj₀ (e d).1 (he_not_mem d)⟩
  have h_at_most_one : ∀ j d e_pt, d ∉ D j → e_pt ∉ D j → d = e_pt := by
    intro j d e_pt hd he_pt
    have get_bad (x : Fin n) (hx : x ∉ D j) :
        ∃ i, ∀ Y ⊆ insert (e x).1 (C j), Y.card = k → v i (C i) < v i Y := by
      have h_not : ¬ ∀ i, ∃ Y ⊆ insert (e x).1 (C j), Y.card = k ∧ v i Y ≤ v i (C i) := by
        intro h_all
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_all⟩)
      obtain ⟨i, hi⟩ := not_forall.mp h_not
      refine ⟨i, fun Y hY1 hY2 => ?_⟩
      by_contra! h_le
      exact hi ⟨Y, hY1, hY2, h_le⟩
    have h_eq_item := few j (e d).1 (e e_pt).1 (he_not_mem d) (he_not_mem e_pt) (get_bad d hd) (get_bad e_pt he_pt)
    have h_sub_eq : (e d : U) = e e_pt := Subtype.ext h_eq_item
    exact e.injective h_sub_eq
  have hall := balanced_ef_one_one_triples_of_single_bad_hall n hn j₀ D h_j₀ h_at_most_one
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp hall
  let f_equiv : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let B : Fin n → Finset (Fin ((k+1)*n)) := fun j => insert (e (f_equiv j)).1 (C j)
  have h_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hj
    dsimp [B]
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
    refine ⟨⟨?_, he_not_mem (f_equiv j₁) j₂⟩, he_not_mem (f_equiv j₂) j₁, sep j₁ j₂ hj⟩
    intro heq
    have h_sub : (e (f_equiv j₁) : U) = e (f_equiv j₂) := Subtype.ext heq
    have : f_equiv j₁ = f_equiv j₂ := e.injective h_sub
    exact hj (f_equiv.injective this)
  have h_cov : ∀ x : Fin ((k+1)*n), ∃ j : Fin n, x ∈ B j := by
    intro x
    by_cases hx : x ∈ Finset.univ.biUnion C
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨i, -, hi⟩ := hx
      refine ⟨i, ?_⟩
      dsimp [B]
      exact Finset.mem_insert_of_mem hi
    · have hxU : x ∈ U := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ x, hx⟩
      let j := f_equiv.symm (e.symm ⟨x, hxU⟩)
      refine ⟨j, ?_⟩
      dsimp [B]
      have hj : (e (f_equiv j)).1 = x := by
        dsimp [j]
        simp
      rw [hj]
      exact Finset.mem_insert_self x (C j)
  have h_unique : ∀ x : Fin ((k+1)*n), ∃! j : Fin n, x ∈ B j := by
    intro x
    obtain ⟨j, hj⟩ := h_cov x
    refine ⟨j, hj, ?_⟩
    intro j' hj'
    by_contra h_ne
    exact Finset.disjoint_left.mp (h_disj j' j h_ne) hj' hj
  let σ : Fin ((k+1)*n) → Fin n := fun x => (h_unique x).choose
  have h_bundle : ∀ j, bundle_of σ j = B j := by
    intro j
    ext x
    simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have h_mem := (h_unique x).choose_spec.1
      exact hx ▸ h_mem
    · intro hx
      have h_spec := (h_unique x).choose_spec.2
      exact (h_spec j hx).symm
  refine ⟨σ, ?_, ?_⟩
  · intro i
    rw [h_bundle i]
    dsimp [B]
    rw [Finset.card_insert_of_notMem (he_not_mem (f_equiv i) i), cards i]
  · intro i j
    have h_safe := (Finset.mem_filter.mp (hf j)).2 i
    obtain ⟨Y', hY'_sub, hY'_card, hY'_v⟩ := h_safe
    change Y' ⊆ insert (e (f_equiv j)).1 (C j) at hY'_sub
    rw [h_bundle i, h_bundle j]
    dsimp [B] at *
    let X : Finset (Fin ((k+1)*n)) := {(e (f_equiv i)).1}
    have hX_sub : X ⊆ insert (e (f_equiv i)).1 (C i) := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hX_card : X.card ≤ 1 := by simp [X]
    have hX_diff : insert (e (f_equiv i)).1 (C i) \ X = C i := by
      dsimp [X]
      rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self _), Finset.sdiff_singleton_eq_erase,
          Finset.erase_eq_of_notMem (he_not_mem (f_equiv i) i)]
    let Y : Finset (Fin ((k+1)*n)) := insert (e (f_equiv j)).1 (C j) \ Y'
    have hY_sub : Y ⊆ insert (e (f_equiv j)).1 (C j) := Finset.sdiff_subset
    have hB_j_card : (insert (e (f_equiv j)).1 (C j)).card = k + 1 := by
      rw [Finset.card_insert_of_notMem (he_not_mem (f_equiv j) j), cards j]
    have hY_card : Y.card ≤ 1 := by
      dsimp [Y]
      rw [Finset.card_sdiff_of_subset hY'_sub, hB_j_card, hY'_card]
      omega
    have hY_diff : insert (e (f_equiv j)).1 (C j) \ Y = Y' := by
      dsimp [Y]
      exact Finset.sdiff_sdiff_eq_self hY'_sub
    refine ⟨X, hX_sub, Y, hY_sub, hX_card, hY_card, ?_⟩
    rw [hX_diff, hY_diff]
    exact hY'_v
