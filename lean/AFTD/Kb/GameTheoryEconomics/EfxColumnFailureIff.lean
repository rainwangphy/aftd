import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteHolderThresholdIff
import AFTD.Kb.GameTheoryEconomics.IsEfxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efx_column_failure_iff

Topic: fair_division   Node: 11a677435e66

Provenance: original. Related work: OP-7, IN-3724, merge.md. Reduction for arXiv:2208.08782 §4.1 Open Problem 2 extended to bonus columns of monotone valuations. The hypothesis hdelete represents the smaller instances, supplied for five additive agents by the external four-agent theorem arXiv:2612.45371. The continuous map in arXiv:2510.04915 instead seeks existence.

Fix monotone real bundle valuations on m goods for n agents and a good g. Assume that for each i there is an allocation giving i exactly g in which all EFX comparisons among the other agents hold. Add a nonnegative bonus t_i to agent i's value of every bundle containing g. Some bonus vector admits no complete EFX allocation if and only if at some strictly positive bonus vector every agent can receive g in a complete EFX allocation and in every complete EFX allocation the holder of g values her own bundle exactly as much as some other agent's bundle with one good removed.
-/

theorem efx_column_failure_iff {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (g : Fin m)
    (hv : ∀ i, Monotone (v i))
    (hdelete : ∀ i, ∃ σ : Fin m → Fin n, bundle_of σ i = {g} ∧
      ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
        v j ((bundle_of σ k).erase x) ≤ v j (bundle_of σ j)) :
    let V := fun (t : Fin n → ℝ) i (B : Finset (Fin m)) =>
      v i B + if g ∈ B then t i else 0
    (∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ ¬ ∃ σ, is_efx_allocation (V t) σ) ↔
    (∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧
      (∀ i, ∃ σ, is_efx_allocation (V s) σ ∧ σ g = i) ∧
      ∀ σ, is_efx_allocation (V s) σ → ∃ j, σ g ≠ j ∧ ∃ x ∈ bundle_of σ j,
        V s (σ g) ((bundle_of σ j).erase x) = V s (σ g) (bundle_of σ (σ g))) := by
  classical
  intro V
  let P (σ : Fin m → Fin n) (t : Fin n → ℝ) :=
    ∀ i, i ≠ σ g → ∀ j, i ≠ j → ∀ x ∈ bundle_of σ j,
      V t i ((bundle_of σ j).erase x) ≤ v i (bundle_of σ i)
  have hmono (σ) : Antitone (P σ) := by
    intro s t hst h i hi j hij x hx
    apply le_trans _ (h i hi j hij x hx)
    apply add_le_add_right
    split
    · exact hst i
    · exact le_rfl
  have hc (σ) : IsClosed {t | P σ t} := by
    simp only [P, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    apply isClosed_le
    · dsimp only [V]
      by_cases h : g ∈ (bundle_of σ j).erase x <;> simp only [h, ↓reduceIte] <;> fun_prop
    · exact continuous_const
  have hfree : ∀ i, ∃ σ, σ g = i ∧ ∀ t, P σ t := by
    intro i
    obtain ⟨σ, he, h⟩ := hdelete i
    have hg : σ g = i := by
      have : g ∈ bundle_of σ i := by simp [he]
      simpa [bundle_of] using this
    refine ⟨σ, hg, ?_⟩
    intro t j hj k hjk x hx
    rw [hg] at hj
    by_cases hk : k = i
    · subst k
      rw [he] at hx ⊢
      obtain rfl := Finset.mem_singleton.mp hx
      simpa [V] using hv j (Finset.empty_subset (bundle_of σ j))
    · have hnot : g ∉ (bundle_of σ k).erase x := by simp [bundle_of, hg, Ne.symm hk]
      simpa [V, hnot] using h j k hj hk hjk x hx
  let d (σ : Fin m → Fin n) (x : Fin m) :=
    if σ g = σ x then 0 else
      v (σ g) ((bundle_of σ (σ x)).erase x) - v (σ g) (bundle_of σ (σ g))
  let D (σ : Fin m → Fin n) := insert (0 : ℝ) (Finset.univ.image (d σ))
  have hne (σ) : (D σ).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let cost (σ) := (D σ).max' (hne σ)
  have hle (σ) (x) : d σ x ≤ cost σ :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hd (σ : Fin m → Fin n) (t : Fin n → ℝ) (j) (hj : σ g ≠ j) (x) (hx : x ∈ bundle_of σ j) :
      d σ x = V t (σ g) ((bundle_of σ j).erase x) - v (σ g) (bundle_of σ (σ g)) := by
    have he : σ x = j := (Finset.mem_filter.mp hx).2
    simp [d, he, hj, V, bundle_of]
  have ho (σ : Fin m → Fin n) (t : Fin n → ℝ) :
      V t (σ g) (bundle_of σ (σ g)) = v (σ g) (bundle_of σ (σ g)) + t (σ g) := by
    simp [V, bundle_of]
  have hefx (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (σ : Fin m → Fin n) :
      is_efx_allocation (V t) σ ↔ P σ t ∧ cost σ ≤ t (σ g) := by
    constructor
    · intro h
      constructor
      · intro i hi j hij x hx
        have hg : g ∉ bundle_of σ i := by simp [bundle_of, Ne.symm hi]
        have h' := h i j hij x hx
        simpa only [V, if_neg hg, add_zero] using h'
      · apply Finset.max'_le
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ht _
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hx : σ g = σ x
        · simpa [d, hx] using ht (σ x)
        · have hx' : x ∈ bundle_of σ (σ x) := by simp [bundle_of]
          rw [hd σ t _ hx x hx', sub_le_iff_le_add', ← ho]
          exact h _ _ hx x hx'
    · rintro ⟨hp, hcost⟩ i j hij x hx
      by_cases hi : i = σ g
      · subst i
        have h := (hle σ x).trans hcost
        rwa [hd σ t j hij x hx, sub_le_iff_le_add', ← ho] at h
      · have hg : g ∉ bundle_of σ i := by simp [bundle_of, Ne.symm hi]
        simpa only [V, if_neg hg, add_zero] using hp i hi j hij x hx
  have hmain := finite_holder_threshold_iff (fun σ : Fin m → Fin n => σ g) cost P
    hmono hc hfree 0
  constructor
  · rintro ⟨t, ht, hf⟩
    obtain ⟨s, hs, hall, hmin⟩ := hmain.mp ⟨t, ht, by
      rintro ⟨σ, h⟩
      exact hf ⟨σ, (hefx t ht σ).mpr h⟩⟩
    have hs' : ∀ i, 0 ≤ s i := fun i => (hs i).le
    refine ⟨s, hs, ?_, ?_⟩
    · intro i
      obtain ⟨σ, he, hp, hcost⟩ := hall i
      exact ⟨σ, (hefx s hs' σ).mpr ⟨hp, he.symm ▸ hcost⟩, he⟩
    · intro σ hσ
      obtain ⟨hp, hcost⟩ := (hefx s hs' σ).mp hσ
      have he := hmin σ hp hcost
      have hm : s (σ g) ∈ D σ := he ▸ Finset.max'_mem _ (hne σ)
      have hn : s (σ g) ≠ 0 := (hs _).ne'
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hm).resolve_left hn)
      have hj : σ g ≠ σ x := by
        intro h
        exact hn (hx.symm.trans (if_pos h))
      have hx' : x ∈ bundle_of σ (σ x) := by simp [bundle_of]
      refine ⟨σ x, hj, x, hx', ?_⟩
      rwa [hd σ s _ hj _ hx', sub_eq_iff_eq_add', ← ho] at hx
  · rintro ⟨s, hs, hall, htie⟩
    have hs' : ∀ i, 0 ≤ s i := fun i => (hs i).le
    have hex : ∀ i, ∃ σ, σ g = i ∧ P σ s ∧ cost σ ≤ s i := by
      intro i
      obtain ⟨σ, hσ, rfl⟩ := hall i
      exact ⟨σ, rfl, (hefx s hs' σ).mp hσ⟩
    have he : ∀ σ, P σ s → cost σ ≤ s (σ g) → cost σ = s (σ g) := by
      intro σ hp hcost
      obtain ⟨j, hj, x, hx, he⟩ := htie σ ((hefx s hs' σ).mpr ⟨hp, hcost⟩)
      have h := hle σ x
      rw [hd σ s _ hj _ hx, he, ho, add_sub_cancel_left] at h
      exact le_antisymm hcost h
    obtain ⟨t, ht, hf⟩ := hmain.mpr ⟨s, hs, hex, he⟩
    refine ⟨t, ht, ?_⟩
    rintro ⟨σ, hσ⟩
    exact hf ⟨σ, (hefx t ht σ).mp hσ⟩
