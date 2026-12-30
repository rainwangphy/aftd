import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_witness_trim

Topic: fair_division   Node: 4413c36e4007

Provenance: helper lemma. OP-7, IN-3602. Canonical reduction for the two disjoint witness test and any number of teams, extending the witness terminology of arXiv:2612.45371 Theorem 9(i).

For nonnegative additive values, arbitrary real floors and a disjoint partial allocation X, fix an idempotent map t on agents. For each i suppose her value of X(t(i)) lies between her floor and her value of X(i), inclusive. Suppose also that this reference value covers every deletion from each X(j) with j different from both i and t(i). There exist disjoint partial bundles Y with Y(i) a subset of X(i) and every Y(t(i)) unchanged. Every reference value still lies between its floor and the corresponding own value. Now every deletion from every Y(j) is worth at most that reference value to i, even for j=i. For each i with t(i) different from i, all deletions from Y(i) are worth strictly less than the reference value to i.
-/

theorem efx_witness_trim {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (f : Fin n → ℝ)
    (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (t : Fin n → Fin n) (ht : ∀ i, t (t i) = t i)
    (w : ∀ i, f i ≤ additive_valuation (u i) (X (t i)) ∧
      additive_valuation (u i) (X (t i)) ≤ additive_valuation (u i) (X i) ∧
      ∀ j, j ≠ i → j ≠ t i → ∀ g ∈ X j,
        additive_valuation (u i) ((X j).erase g) ≤ additive_valuation (u i) (X (t i))) :
    ∃ Y : Fin n → Finset (Fin m), is_partial_allocation Y ∧
      (∀ i, Y i ⊆ X i ∧ Y (t i) = X (t i)) ∧
      (∀ i, f i ≤ additive_valuation (u i) (Y (t i)) ∧
        additive_valuation (u i) (Y (t i)) ≤ additive_valuation (u i) (Y i)) ∧
      (∀ i j, ∀ g ∈ Y j,
        additive_valuation (u i) ((Y j).erase g) ≤ additive_valuation (u i) (Y (t i))) ∧
      ∀ i, t i ≠ i → ∀ g ∈ Y i,
        additive_valuation (u i) ((Y i).erase g) < additive_valuation (u i) (Y (t i)) := by
  classical
  let F (i : Fin n) := additive_valuation (u i) (X (t i))
  have one (i : Fin n) : ∃ T ⊆ X i, (t i = i → T = X i) ∧
      F i ≤ additive_valuation (u i) T ∧
      (t i ≠ i → ∀ g ∈ T, additive_valuation (u i) (T.erase g) < F i) := by
    by_cases h : t i = i
    · exact ⟨X i,Finset.Subset.refl _,fun _ => rfl,(w i).2.1,fun ne => (ne h).elim⟩
    let C := (X i).powerset.filter (fun S => F i ≤ additive_valuation (u i) S)
    have ne : C.Nonempty := ⟨X i,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),(w i).2.1⟩⟩
    obtain ⟨T,hT,opt⟩ := C.exists_min_image Finset.card ne
    have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    refine ⟨T,sub,fun e => (h e).elim,(Finset.mem_filter.mp hT).2,?_⟩
    intro _ g hg
    by_contra! bound
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hg)) (opt _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),bound⟩))
  choose Y sub fix meets shr using one
  have seat (i) := fix (t i) (ht i)
  have mono (i) {S T : Finset (Fin m)} (h : S ⊆ T) :
      additive_valuation (u i) S ≤ additive_valuation (u i) T :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hu i g)
  refine ⟨Y,fun i j ne => (hd _ _ ne).mono (sub i) (sub j),fun i => ⟨sub i,seat i⟩,
    fun i => ?_,?_,fun i hi g hg => ?_⟩
  · rw [seat]
    exact ⟨(w i).1,meets i⟩
  · intro i j g hg
    by_cases a : j = t i
    · subst j
      exact mono _ (Finset.erase_subset _ _)
    rw [seat]
    by_cases b : j = i
    · subst j
      exact (shr i (Ne.symm a) g hg).le
    exact (mono i (Finset.erase_subset_erase g (sub j))).trans
      ((w i).2.2 j b a g (sub j hg))
  · rw [seat]
    exact shr i hi g hg
