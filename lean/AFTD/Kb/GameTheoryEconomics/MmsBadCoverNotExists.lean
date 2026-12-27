import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBadCover
import AFTD.Kb.GameTheoryEconomics.MmsBlockCountValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# mms_bad_cover_not_exists

Topic: fair_division   Node: 8b902a8f4782

Provenance: helper lemma. step towards mms_threshold_monotone_upper_asymptotic

A bad cover yields no MMS allocation: if the n partitions admit no choice of one block per agent with pairwise disjoint blocks, then taking v_i(S) = #{blocks of P_i contained in S} gives maximin share 1 for every agent, and no allocation reaches 1 for all agents.
-/

theorem mms_bad_cover_not_exists {n m : ℕ} (hn : 1 ≤ n) {P : Fin n → Fin m → Fin n}
    (h : mms_bad_cover n m P) : ¬ mms_exists_monotone n m := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  let v : Fin n → Finset (Fin m) → ℝ :=
    fun i S => if ∃ j, bundle_of (P i) j ⊆ S then 1 else 0
  have ok (i : Fin n) : is_monotone_valuation (v i) ∧ v i ∅ = 0 := by
    have zero : v i ∅ = 0 := by
      apply if_neg
      rintro ⟨j,hj⟩
      obtain ⟨x,hx⟩ := h.1 i j
      exact Finset.notMem_empty x (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
    refine ⟨⟨zero.ge,?_⟩,zero⟩
    intro S T st
    by_cases w : ∃ j, bundle_of (P i) j ⊆ S
    · obtain ⟨j,hj⟩ := w
      have a : ∃ r, bundle_of (P i) r ⊆ S := ⟨j,hj⟩
      have b : ∃ r, bundle_of (P i) r ⊆ T := ⟨j,hj.trans st⟩
      simp [v,a,b]
    simp only [v,if_neg w]
    split <;> norm_num
  have lower (i : Fin n) : 1 ≤ maximin_share (v i) n := by
    unfold maximin_share
    refine le_ciSup_of_le (Set.finite_range _).bddAbove (P i) (le_ciInf fun j => ?_)
    exact (if_pos (show ∃ r, bundle_of (P i) r ⊆ bundle_of (P i) j from
      ⟨j,Finset.Subset.refl _⟩) : v i (bundle_of (P i) j) = 1).ge
  intro he
  obtain ⟨σ,hσ⟩ := he v ok
  apply h.2
  refine ⟨σ,fun i => ?_⟩
  by_contra hw
  have w := (lower i).trans (hσ i)
  norm_num [v,hw] at w
