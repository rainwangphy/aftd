import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_from_cores

Topic: social_choice   Node: 14ad77dcb3be

Provenance: helper lemma. OP-22, arXiv:2007.01795, open question 2. Greedy cohesive groups for one size and the adjacent pair result arXiv:2302.01989, Proposition 8, motivate using nested cores at several sizes.

For an approval profile and an arbitrary predicate on committee sizes, suppose there is a nested sequence of candidate sets U indexed by natural numbers, with at most k candidates at each k up to m. If at every such k satisfying the predicate all cohesive groups have an adequately represented voter in U k, then some ranking has EJR at all those sizes.
-/

open Finset in

theorem ejr_ranking_from_cores {n m : ℕ} (A : Fin n → Finset (Fin m))
    (P : ℕ → Prop) (U : ℕ → Finset (Fin m)) (mon : Monotone U)
    (cost : ∀ k, k ≤ m → (U k).card ≤ k)
    (sat : ∀ k, k ≤ m → P k → ∀ l, 1 ≤ l → ∀ G : Finset (Fin n),
      is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ U k).card) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m → P k →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  classical
  -- Sort by the first core that requires each candidate, with a sentinel after m.
  have later (c : Fin m) : ∃ t, c ∈ U t ∨ m < t :=
    ⟨m+1, Or.inr (Nat.lt_succ_self m)⟩
  let due := fun c => Nat.find (later c)
  let π := Tuple.sort due
  refine ⟨π.symm, ?_⟩
  intro k hk hp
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
  constructor
  · calc
      _ = (univ.filter fun j : Fin m => j.val < k).card :=
        Finset.card_equiv π.symm (fun c => by simp)
      _ = k := by rw [Fin.card_filter_val_lt, min_eq_right hk]
  · intro l hl G hG
    obtain ⟨i,hi,rep⟩ := sat k hk hp l hl G hG
    exact ⟨i,hi,rep.trans (card_le_card (inter_subset_inter_left sub))⟩
