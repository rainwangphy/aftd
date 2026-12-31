import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrHighRepresentativePair
import AFTD.Kb.GameTheoryEconomics.EjrEarlySeedChoice
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDisjointDeficits
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_shared_choices_pair

Topic: social_choice   Node: be8bbe3202b2

Provenance: original. Related work: OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Greedily choose the early groups down to level two, keeping every witness inside the seed D. In a failure there must be two disjoint late groups containing over one quota each outside D, both too costly to buy in full. D then contains at least two quotas and at least the maximum early demand above one. The two fresh parts cannot share two approved candidates since they would themselves require a witness inside D. Experiment 95611 has a nested pair by this test with no regular cover for ejr_overlapping_cover_pair.

Let a and ta be committee sizes with integer t at least four and ta at most the candidate count, with n positive voters. Suppose no group qualifies for t+2 seats at the larger size. Each of three conditions suffices for a size-a EJR committee contained in a size-ta EJR committee. The early size is at most four, or some group qualifies early for at least max(2,a−2) seats, or every two disjoint groups qualifying late for t+1 seats have at least two candidates approved by everyone in their union.
-/

open Finset EJRExchange
set_option maxHeartbeats 1300000

theorem ejr_shared_choices_pair {n m a t : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ht : 4 ≤ t) (tm : t*a ≤ m)
    (cap : ∀ G, ¬is_ejr_cohesive_group A (t*a) (t+2) G)
    (link : a ≤ 4 ∨
      (∃ l, 2 ≤ l ∧ a ≤ l+2 ∧ ∃ T, is_ejr_cohesive_group A a l T) ∨
      (∀ G J, is_ejr_cohesive_group A (t*a) (t+1) G →
        is_ejr_cohesive_group A (t*a) (t+1) J → Disjoint J G →
        2 ≤ (univ.filter fun c => ∀ i ∈ G ∪ J, c ∈ A i).card)) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A (t*a) V := by
  classical
  obtain ⟨B,D,_,bd,double,hit⟩ := ejr_early_seed_choice A hn a univ
  let F := univ.filter (is_ejr_cohesive_group A (t*a) (t+1))
  have good : ∀ H ∈ F, is_ejr_cohesive_group A (t*a) (t+1) H := fun _ h => (mem_filter.mp h).2
  refine ejr_high_representative_pair A hn ht tm D B bd double ?_ F good ?_ ?_
  · intro l hl G cg
    obtain ⟨_,i,ig,_,ge⟩ := hit l hl G (subset_univ _) cg
    exact ⟨i,ig,ge⟩
  · intro r big G cg _
    have upper : r ≤ t+1 := by
      by_contra! z
      have le : t+2 ≤ r := by omega
      exact cap G ⟨(Nat.mul_le_mul_right _ le).trans cg.1, le.trans cg.2⟩
    have eq : r = t+1 := by omega
    subst r
    exact ⟨le_rfl,G,mem_filter.mpr ⟨mem_univ _,cg⟩,fun i ig => ⟨i,ig,Subset.rfl⟩⟩
  intro G g J j x y dis
  let X := (G \ D) ∪ (J \ D)
  have apart : Disjoint (G \ D) (J \ D) := dis.symm.mono sdiff_subset sdiff_subset
  have large : 2*n < X.card*a := by
    rw [show X.card = (G \ D).card + (J \ D).card from card_union_of_disjoint apart,add_mul,two_mul]
    exact Nat.add_lt_add x.1 y.1
  have out : Disjoint D X := by
    apply disjoint_left.mpr
    intro i d f
    rcases mem_union.mp f with h|h <;> exact (mem_sdiff.mp h).2 d
  have few : D.card*a + 2*n < a*n := by
    have h : (D ∪ X).card ≤ n := by simpa using card_le_univ (D ∪ X)
    rw [card_union_of_disjoint out] at h
    have v := Nat.mul_le_mul_right a h
    rw [add_mul,mul_comm n a] at v
    omega
  rcases link with low | ⟨l,hl,big,T,co⟩ | shared
  · have ne : (D ∩ G).Nonempty := by
      rw [← card_pos]
      have size := (good G g).1
      have less := x.2
      by_contra! empty
      rw [Nat.eq_zero_of_le_zero empty,zero_mul,add_zero] at less
      linarith only [size,less]
    obtain ⟨i,d⟩ := ne
    have two : 2 ≤ B.card := (double i (mem_inter.mp d).1).trans (card_le_card inter_subset_right)
    have q := (Nat.mul_le_mul_right n two).trans bd
    linarith only [q,few,Nat.mul_le_mul_right n low]
  · have q := (hit l hl T (subset_univ _) co).1
    linarith only [q,few,Nat.mul_le_mul_right n big]
  have co : is_ejr_cohesive_group A a 2 X := by
    refine ⟨large.le,(shared G J (good G g) (good J j) dis).trans (card_le_card ?_)⟩
    intro c h
    refine mem_filter.mpr ⟨mem_univ _,fun i r => (mem_filter.mp h).2 i ?_⟩
    exact union_subset_union sdiff_subset sdiff_subset r
  obtain ⟨_,i,ix,id,_⟩ := hit 2 le_rfl X (subset_univ _) co
  exact disjoint_left.mp out id ix
