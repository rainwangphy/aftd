import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFundedInversion
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_inversion

Topic: social_choice   Node: f8ce5ba36f10

Provenance: original. Related work: IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

If a finite approval profile with positive voter count n has no ranking satisfying EJR at every prefix from zero through the number of candidates m, then there is a path of at least two directed steps on pairs (W,T) of candidate sets with T nonempty. At each pair let G be the voters approving all of T and fewer than |T| members of W. G contains two distinct ballots and its deadline floor(n|T|/|G|) is at most m. At every step the two groups share a voter and strictly decrease in size. The first step strictly increases |T|, and the last strictly decreases the deadline.
-/

open Finset EJRBarrier EJRCamp EJRPaths EJRSchedule

theorem ejr_ranking_inversion {n m : ℕ} (A : Fin n → Ballot m) (hn : 0 < n)
    (bad : ¬ ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k)) :
    ∃ a b i j : Mark m, contact A univ a b ∧ a.2.card < b.2.card ∧
      Relation.ReflTransGen (contact A univ) b i ∧ contact A univ i j ∧
      priority A univ j < priority A univ i := by
  have pos : 0 < (univ : Finset (Fin n)).card := by simpa using hn
  apply ejr_funded_inversion A univ pos
  intro ok
  apply bad
  obtain ⟨U,mu,v⟩ := EJRCamp.finish pos ok
  have z := ejr_ranking_from_cores A (fun _ => True) U mu (fun k hk => (v k hk).1)
  suffices q : ∀ k, k ≤ m → True → ∀ l, 1 ≤ l → ∀ G : Finset (Fin n),
      is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ U k).card by
    simpa using z q
  intro k km _ l hl G cl
  have due := cl.1
  have pg : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos hl hn).trans_le due)
  have lt : l*n < (k+1)*G.card := by rw [add_mul,one_mul,mul_comm k]; omega
  exact (v k km).2 l hl G (subset_univ _) (by simpa using lt) cl.2
