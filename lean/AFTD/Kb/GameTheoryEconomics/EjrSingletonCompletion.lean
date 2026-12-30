import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSingletonSlots
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_singleton_completion

Topic: social_choice   Node: 39f6935d1f38

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. All-prefix EJR rankings via nested individual supplements and disjoint common approvals. Compare arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3.

Any monotone public schedule satisfying all cohesive claims of level above floor(k/n) yields a full EJR ranking if its size plus the sum of current individual shortfalls below floor(k/n) is at most k at every deadline.
-/

open Finset

theorem ejr_singleton_completion {m n : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (M : ℕ → Finset (Fin m)) (mon : Monotone M)
    (cost : ∀ k, k ≤ m → (M k).card + ∑ i, (k/n - (A i ∩ M k).card) ≤ k)
    (above : ∀ k, k ≤ m → ∀ l, k/n < l → ∀ G : Finset (Fin n),
      is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ M k).card) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  choose D grow valid using fun i => ejr_singleton_slots n M (A i) mon
  let T := fun k => M k ∪ univ.biUnion (fun i => D i k)
  have mono : Monotone T := by
    intro j k jk
    apply union_subset_union (mon jk)
    intro c cj
    obtain ⟨i,u,b⟩ := mem_biUnion.mp cj
    exact mem_biUnion.mpr ⟨i,u,grow i jk b⟩
  have budget k (hk : k ≤ m) : (T k).card ≤ k := by
    let X := fun i => D i k \ M k
    have sub : T k ⊆ M k ∪ univ.biUnion X := by
      intro c h
      by_cases e : c ∈ M k
      · exact mem_union_left _ e
      obtain ⟨i,u,b⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left e)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,u,mem_sdiff.mpr ⟨b,e⟩⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans (le_trans ?_ (cost k hk)))
    exact Nat.add_le_add_left (card_biUnion_le.trans
      (sum_le_sum fun i _ => (valid i k hk).2.2)) _
  obtain ⟨σ,hs⟩ := ejr_ranking_from_cores A (fun _ => True) T mono budget (by
    intro k hk _ l hl G h
    by_cases e : k/n < l
    · obtain ⟨i,b,u⟩ := above k hk l e G h
      exact ⟨i,b,u.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
    have pos := (Nat.mul_pos hl hn).trans_le h.1
    obtain ⟨i,b⟩ := card_pos.mp (Nat.pos_of_mul_pos_right pos)
    have many : l ≤ (A i).card := h.2.trans (card_le_card
      fun c hc => (mem_filter.mp hc).2 i b)
    refine ⟨i,b,(le_min (le_of_not_gt e) many).trans ((valid i k hk).2.1.trans (card_le_card ?_))⟩
    exact fun c hc => mem_inter.mpr ⟨(valid i k hk).1 hc,
      mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hc⟩)⟩)
  exact ⟨σ, fun k hk => hs k hk trivial⟩
