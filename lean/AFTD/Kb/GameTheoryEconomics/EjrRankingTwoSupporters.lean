import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrEqualBlockSelection
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfBlockDeadlines
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_ranking_two_supporters

Topic: social_choice   Node: c1b64c4b923b

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Reserving seats for disjoint groups in the monotone core construction for all prefix sizes.

If each candidate is approved by at most two voters, a single ranking satisfies EJR at every prefix size for any nonempty electorate.
-/

open Finset

theorem ejr_ranking_two_supporters {n m : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (sparse : ∀ c, (univ.filter fun i => c ∈ A i).card ≤ 2) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  obtain ⟨R,sizes,dis,hit⟩ := ejr_equal_block_selection A (show 0 < 2 by decide)
  refine ejr_ranking_of_block_deadlines A hn (show 0 < 1 by decide) R
    (fun B b => by rw [sizes B b]; decide) dis ?_
  intro k _ l hl G h
  obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le hl h.2)
  have bound : G.card ≤ 2 := by
    refine le_trans (card_le_card ?_) (sparse c)
    exact fun i e => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 i e⟩
  by_cases e : G.card = 2
  · obtain ⟨B,b,meet,z⟩ := hit G e
    refine Or.inr ⟨B,b,meet,?_,h.2.trans z⟩
    rw [sizes B b,← e]
    exact h.1
  · have p := lt_of_lt_of_le (Nat.mul_pos hl hn) h.1
    have u : G.card = 1 := by
      by_cases z : G.card = 0
      · simp [z] at p
      omega
    exact Or.inl ⟨u.ge,by simpa [u] using h.1⟩
