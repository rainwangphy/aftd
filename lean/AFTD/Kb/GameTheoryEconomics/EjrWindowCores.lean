import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrLargestBlock
import AFTD.Kb.GameTheoryEconomics.EjrWindowBlockCost

/-!
# ejr_window_cores

Topic: social_choice   Node: 3b42c5c5c2ad

Provenance: helper lemma. OP-22, arXiv:2007.01795, open question 2. Greedy cohesive groups for one size and the adjacent pair result arXiv:2302.01989, Proposition 8, motivate using nested cores at several sizes.

Suppose n and t are positive and every demand in a t-cohesive group is below t. Assume t is at most a plus two or every positive t-cohesive demand l satisfies (t minus a) times l at most t. For every subset S of the electorate, there is a monotone sequence of candidate sets U that satisfies all EJR representation requirements of groups inside S at every k from a to t, with fewer than |S|k/n plus one candidates and at most |S|k/n candidates when S has size at most n/2.
-/

open Finset
set_option maxHeartbeats 1600000 in

theorem ejr_window_cores {n m t a : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (ht : 0 < t) (proper : ∀ l G, is_ejr_cohesive_group A t l G → l < t)
    (range_ok : t ≤ a+2 ∨ ∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A t l G → (t-a)*l ≤ t)
    (S : Finset (Fin n)) :
    ∃ U : ℕ → Finset (Fin m), Monotone U ∧
      ∀ k, a ≤ k → k ≤ t →
        ((U k).card*n < S.card*k+n ∧ (2*S.card ≤ n → (U k).card*n ≤ S.card*k)) ∧
        ∀ r, 1 ≤ r → ∀ H ⊆ S, is_ejr_cohesive_group A k r H →
          ∃ i ∈ H, r ≤ (A i ∩ U k).card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    have up (k : ℕ) (le : k ≤ t) (r) (H) (h : is_ejr_cohesive_group A k r H) :
        is_ejr_cohesive_group A t r H :=
      ⟨h.1.trans (Nat.mul_le_mul_left _ le),h.2⟩
    by_cases h : ∃ l, 1 ≤ l ∧ ∃ G ⊆ S, is_ejr_cohesive_group A t l G
    · obtain ⟨L,G,pos,sub,nonempty,co,best⟩ := ejr_largest_block A S hn h
      obtain ⟨V,mon,ihv⟩ := ih (S \ G) (sdiff_ssubset sub nonempty)
      obtain ⟨C,common,csize⟩ := exists_subset_card_eq co.2
      obtain ⟨D,subD,dsize⟩ := exists_subset_card_eq (show L-1 ≤ C.card by omega)
      let B := fun k => if L*n ≤ G.card*k then C else D
      have inc : Monotone B := by
        intro j k le
        unfold B
        by_cases bj : L*n ≤ G.card*j
        · rw [if_pos bj, if_pos (bj.trans (Nat.mul_le_mul_left _ le))]
        · rw [if_neg bj]
          split
          · exact subD
          · exact Subset.rfl
      refine ⟨fun k => V k ∪ B k, fun _ _ e => union_subset_union (mon e) (inc e),?_⟩
      intro k ak kt
      obtain ⟨⟨cap,small⟩,sat⟩ := ihv k ak kt
      have bc : (B k).card = if L*n ≤ G.card*k then L else L-1 := by
        unfold B
        split <;> assumption
      refine ⟨?_,?_⟩
      · dsimp only
        have within : t ≤ k+2 ∨ (t-k)*L ≤ t := by
          rcases range_ok with short | bounded
          · left; omega
          · exact Or.inr ((Nat.mul_le_mul_right L (Nat.sub_le_sub_left ak t)).trans
              (bounded L pos G co))
        have charge := ejr_window_block_cost hn ht kt within pos co.1 (proper _ _ co)
        rw [← bc] at charge
        have price := Nat.mul_le_mul_right n (card_union_le (V k) (B k))
        rw [add_mul] at price
        have part := card_sdiff_add_card_eq_card sub
        have total := congrArg (fun x : ℕ => x*k) part
        change ((S \ G).card + G.card)*k = S.card*k at total
        rw [add_mul] at total
        have smax := card_le_univ S
        rw [Fintype.card_fin] at smax
        by_cases g : 2*G.card ≤ n ∨ (t-k)*L ≤ t
        · rw [if_pos g, if_pos g] at charge
          exact ⟨by omega,fun z => by have := small (by omega); omega⟩
        · rw [if_neg g, if_neg g] at charge
          have := small (by omega)
          constructor <;> omega
      · intro r hr H hs hc
        by_cases dis : Disjoint H G
        · obtain ⟨i,hi,p⟩ := sat r hr H
            (fun i hi => mem_sdiff.mpr ⟨hs hi,disjoint_left.mp dis hi⟩) hc
          exact ⟨i,hi,p.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
        obtain ⟨i,hi,hg⟩ := not_disjoint_iff.mp dis
        obtain ⟨le,tie⟩ := best r hr H hs (up k kt r H hc)
        have enough : r ≤ (B k).card := by
          rw [bc]
          split
          · exact le
          · have ne : r ≠ L := by
              intro eq
              have := hc.1.trans (Nat.mul_le_mul_right k (tie eq))
              rw [eq] at this
              omega
            omega
        refine ⟨i,hi,enough.trans (card_le_card ?_)⟩
        have subC : B k ⊆ C := by unfold B; split <;> first | exact Subset.rfl | exact subD
        intro c hc
        exact mem_inter.mpr ⟨(mem_filter.mp (common (subC hc))).2 i hg,mem_union_right _ hc⟩
    · refine ⟨fun _ => ∅,fun _ _ _ => Subset.rfl,?_⟩
      intro k ak kt
      refine ⟨by simp; omega,?_⟩
      intro r hr H hs hc
      exact (h ⟨r,hr,H,hs,up k kt r H hc⟩).elim
