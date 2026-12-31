import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores

/-!
# ejr_camp_rank

Topic: social_choice   Node: 370ee4ad8533

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

A nested plan meeting all strict quota demands in the full electorate and using at most k candidates at every k up to m gives one permutation whose first k candidates meet all those demands for every k.
-/

open Finset EJRCamp

theorem ejr_camp_rank {n m : ℕ} {A : Fin n → Finset (Fin m)}
    (plan : ready A univ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      ∀ l : ℕ, 1 ≤ l → ∀ G : Finset (Fin n), l*n < (k+1)*G.card →
        l ≤ (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card →
        ∃ i ∈ G, l ≤ (A i ∩ (univ.filter fun c => (σ c).val < k)).card := by
  obtain ⟨U,mon,good⟩ := plan
  have cost k hk := (good k hk).1
  classical
  -- Sort by the first core that requires each candidate, with a sentinel after m.
  have later (c : Fin m) : ∃ t, c ∈ U t ∨ m < t :=
    ⟨m+1, Or.inr (Nat.lt_succ_self m)⟩
  let due := fun c => Nat.find (later c)
  let π := Tuple.sort due
  refine ⟨π.symm, ?_⟩
  intro k hk
  have required (c : Fin m) : due c ≤ k ↔ c ∈ U k := by
    constructor
    · intro h
      rcases Nat.find_spec (later c) with hc | hlate
      · exact mon h hc
      · exact (not_lt_of_ge (h.trans hk) hlate).elim
    · exact fun hc => Nat.find_min' (later c) (Or.inl hc)
  have count : (univ.filter fun j => (due ∘ π) j ≤ k).card = (U k).card := by
    refine Finset.card_equiv π fun j => ?_
    rw [mem_filter, and_iff_right (mem_univ _)]
    exact required (π j)
  have sub : U k ⊆ univ.filter (fun c => (π.symm c).val < k) := by
    intro c hc
    have early : (due ∘ π) (π.symm c) ≤ k := by
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact (required c).mpr hc
    have hlt := (Tuple.lt_card_le_iff_apply_le_of_monotone
      (j := π.symm c) (a := k) (Tuple.monotone_sort due)).mpr early
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hlt (count.le.trans (cost k hk))⟩
  intro l hl G due many
  obtain ⟨i,ig,rep⟩ := (good k hk).2 l hl G (subset_univ _) (by simpa using due) many
  exact ⟨i,ig,rep.trans (card_le_card (inter_subset_inter_left sub))⟩
