import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfHighBlocks
import AFTD.Kb.GameTheoryEconomics.EjrEqualBlockSelection
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_three_supporters

Topic: social_choice   Node: 2e16724498aa

Provenance: original. Related work: IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. All-prefix EJR rankings via nested individual supplements and disjoint common approvals. Compare arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3.

For a nonempty electorate, if at most three voters approve each candidate, a single ranking satisfies extended justified representation at every prefix. Ballot lengths and the number of candidates with the same supporters are unrestricted.
-/

open Finset

theorem ejr_ranking_three_supporters {n m : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (sparse : ∀ c, (univ.filter fun i => c ∈ A i).card ≤ 3) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  obtain ⟨R,sizes,dis,hit⟩ := ejr_equal_block_selection A (show 0 < 3 by decide)
  refine ejr_ranking_of_high_blocks A hn (show 0 < 2 by decide) R
    (fun B b => by rw [sizes B b]; decide) dis ?_
  intro k _ l hl G h
  obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hl) h.2)
  have bound : G.card ≤ 3 := by
    refine le_trans (card_le_card ?_) (sparse c)
    exact fun i e => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 i e⟩
  by_cases e : G.card = 3
  · obtain ⟨B,b,meet,z⟩ := hit G e
    refine Or.inr ⟨B,b,meet,?_,h.2.trans z⟩
    rw [sizes B b,← e]
    exact h.1
  · have two : 2 ≤ G.card := by
      by_contra! e
      have small : G.card * k ≤ k := by simpa using Nat.mul_le_mul_right k (show G.card ≤ 1 by omega)
      exact hl.not_ge ((Nat.le_div_iff_mul_le hn).mpr (h.1.trans small))
    have eq : G.card = 2 := by omega
    exact Or.inl ⟨two, by simpa [eq,Nat.mul_comm k] using h.1⟩
