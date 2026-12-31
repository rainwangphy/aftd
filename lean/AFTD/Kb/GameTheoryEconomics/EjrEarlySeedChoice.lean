import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrLargestBlock
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_early_seed_choice

Topic: social_choice   Node: 054ff8ed530c

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Adapt the early seed induction of ejr_high_of_adaptive_purchases. Retain both the witness inside the covered voters and the lower bound on their mass from the first maximum-level block.

For a profile of n positive voters at size a, on any subset S one can choose candidates B and voters D in S so that n times the candidate count is at most a times the voter count, and every voter in D approves at least two chosen candidates. For every early cohesive group in S at level r at least two, D has mass at least r at voter mass a/n and contains a member of that group approving at least r chosen candidates.
-/

namespace EJRCoverSeed
open Finset
variable {n m a b L : ℕ}

private def seedHits (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) :=
  (A i ∩ W).card

private lemma seedMore {A : Fin n → Finset (Fin m)} {V W : Finset (Fin m)} (vw : V ⊆ W)
    (i : Fin n) : seedHits A V i ≤ seedHits A W i := card_le_card (inter_subset_inter_left vw)

end EJRCoverSeed
open EJRCoverSeed Finset
set_option maxHeartbeats 1100000

theorem ejr_early_seed_choice {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n) (a : ℕ)
    (S : Finset (Fin n)) :
    ∃ (B : Finset (Fin m)) (Z : Finset (Fin n)), Z ⊆ S ∧
      B.card*n ≤ Z.card*a ∧ (∀ i ∈ Z, 2 ≤ (A i ∩ B).card) ∧
      ∀ r, 2 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        r*n ≤ Z.card*a ∧ ∃ i ∈ G, i ∈ Z ∧ r ≤ (A i ∩ B).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ r, 2 ≤ r ∧ ∃ G ⊆ S, is_ejr_cohesive_group A a r G
    · obtain ⟨r,r2,G,gs,co⟩ := h
      obtain ⟨s,H,_,hs,ne,ok,best⟩ :=
        ejr_largest_block A S hn (t := a) ⟨r,by omega,G,gs,co⟩
      have maxr := (best r (by omega) G gs co).1
      have strict : S \ H ⊂ S := by
        obtain ⟨i,h⟩ := ne
        exact ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (hs h))).2 h⟩
      obtain ⟨B,Z,zs,cost,pair,old⟩ := ih _ strict
      obtain ⟨F,fs,fc⟩ := exists_subset_card_eq ok.2
      have good (i) (hi : i ∈ H) : s ≤ seedHits A (B ∪ F) i := by
        rw [← fc]
        exact card_le_card fun c hc => mem_inter.mpr
          ⟨(mem_filter.mp (fs hc)).2 i hi,mem_union_right _ hc⟩
      refine ⟨B ∪ F,Z ∪ H,union_subset (zs.trans sdiff_subset) hs,?_,?_,?_⟩
      · have dis : Disjoint Z H := disjoint_left.mpr fun i h => (mem_sdiff.mp (zs h)).2
        rw [card_union_of_disjoint dis,add_mul]
        have h := Nat.mul_le_mul_right n (card_union_le B F)
        rw [fc,add_mul] at h
        exact h.trans (Nat.add_le_add cost ok.1)
      · intro i hi
        rcases mem_union.mp hi with h|h
        · exact (pair i h).trans (seedMore subset_union_left i)
        exact (r2.trans maxr).trans (good i h)
      intro l hl T ts valid
      constructor
      · exact (Nat.mul_le_mul_right n (best l (by omega) T ts valid).1).trans
          (ok.1.trans (Nat.mul_le_mul_right a (card_le_card subset_union_right)))
      by_cases touch : ∃ i ∈ T, i ∈ H
      · obtain ⟨i,it,mem⟩ := touch
        exact ⟨i,it,mem_union_right _ mem,(best l (by omega) T ts valid).1.trans (good i mem)⟩
      obtain ⟨_,i,it,iz,done⟩ := old l hl T
        (fun i it => mem_sdiff.mpr ⟨ts it,fun e => touch ⟨i,it,e⟩⟩) valid
      exact ⟨i,it,mem_union_left _ iz,done.trans (seedMore subset_union_left i)⟩
    refine ⟨∅,∅,empty_subset _,by simp,by simp,?_⟩
    exact fun r hr G gs ok => (h ⟨r,hr,G,gs,ok⟩).elim
