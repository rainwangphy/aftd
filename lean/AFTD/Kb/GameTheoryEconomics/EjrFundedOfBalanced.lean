import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFundedBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores

/-!
# ejr_funded_of_balanced

Topic: social_choice   Node: 3a68dbde5926

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

If the family of distinct ballots in a nonempty subelectorate is balanced, it has a funded plan. Balance means that in any family R containing the empty committee, label each W in R by a nonempty T that some ballot contains while approving fewer than |T| winners in W. Label each outgoing insertion by a subset Q of the enlarged committee containing the newcomer. Some nonzero multiset of outgoing insertions then has, for every ballot, the sum of |Q| where it qualifies for the source label bounded by the sum of |T| where it meets Q.
-/

namespace EJRPaths
open Finset EJRBarrier EJRCamp
variable {m : ℕ}
abbrev Step (m : ℕ) := Ballot m × Fin m
def boundary (R : Finset (Ballot m)) : Finset (Step m) :=
  univ.filter fun e => e.1 ∈ R ∧ insert e.2 e.1 ∉ R
def claim (T : Ballot m → Ballot m) (Q : Step m → Ballot m)
    (V : Ballot m) (e : Step m) : ℕ :=
  if T e.1 ⊆ V ∧ (V ∩ e.1).card < (T e.1).card then (Q e).card else 0
def charge (T : Ballot m → Ballot m) (Q : Step m → Ballot m)
    (V : Ballot m) (e : Step m) : ℕ :=
  if ¬ Disjoint V (Q e) then (T e.1).card else 0
def balanced (B : Finset (Ballot m)) : Prop :=
  ∀ R : Finset (Ballot m), ∅ ∈ R → ∀ (T : Ballot m → Ballot m) (Q : Step m → Ballot m),
    (∀ W ∈ R, (T W).Nonempty ∧ ∃ V ∈ B, T W ⊆ V ∧ (V ∩ W).card < (T W).card) →
    (∀ e ∈ boundary R, e.2 ∈ Q e ∧ Q e ⊆ insert e.2 e.1) →
    ∃ w : Step m → ℕ, (∃ e ∈ boundary R, 0 < w e) ∧ ∀ V ∈ B,
      (∑ e ∈ boundary R, w e * claim T Q V e) ≤ ∑ e ∈ boundary R, w e * charge T Q V e

lemma unpaid {n : ℕ} {A : Fin n → Ballot m} {S : Finset (Fin n)}
    {T : Ballot m → Ballot m} {Q : Step m → Ballot m} {k : ℕ} {e : Step m}
    (ne : e.2 ∈ Q e)
    (a : (T e.1).card * S.card < (k+1) * (low A S e.1 (T e.1)).card)
    (b : (k+1) * (fans A S (Q e)).card ≤ (Q e).card * S.card) :
    (∑ i ∈ S, charge T Q (A i) e) < ∑ i ∈ S, claim T Q (A i) e := by
  have qp : 0 < (Q e).card := card_pos.mpr ⟨_,ne⟩
  simp only [charge,claim,← sum_filter,sum_const,smul_eq_mul]
  change (fans A S (Q e)).card * (T e.1).card < (low A S e.1 (T e.1)).card * (Q e).card
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (k+1))
  calc
    _ = ((k+1) * (fans A S (Q e)).card) * (T e.1).card := by ring
    _ ≤ ((Q e).card * S.card) * (T e.1).card := Nat.mul_le_mul_right _ b
    _ = (T e.1).card * S.card * (Q e).card := by ring
    _ < (k+1) * (low A S e.1 (T e.1)).card * (Q e).card := Nat.mul_lt_mul_of_pos_right a qp
    _ = _ := by ring
end EJRPaths

open EJRPaths EJRBarrier EJRCamp Finset

theorem ejr_funded_of_balanced {n m : ℕ} (A : Fin n → Ballot m) (S : Finset (Fin n))
    (pos : 0 < S.card) (balance : balanced (S.image A)) : funded A S := by
  classical
  by_contra no
  obtain ⟨R,root,h⟩ := (ejr_funded_barrier_iff A S pos).mp no
  choose! k le T row using h
  have outs : ∀ e ∈ boundary R, ∃ Q : Ballot m, Q ⊆ insert e.2 e.1 ∧ e.2 ∈ Q ∧
      (k e.1+1) * (fans A S Q).card ≤ Q.card * S.card := by
    intro e he
    obtain ⟨r,out⟩ := (mem_filter.mp he).2
    exact (row e.1 r).2.2.2.2.2 e.2 out
  choose! Q sub cq overs using outs
  have real : ∀ W ∈ R, (T W).Nonempty ∧
      ∃ V ∈ S.image A, T W ⊆ V ∧ (V ∩ W).card < (T W).card := by
    intro W r
    have two := (row W r).2.1
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (low A S W (T W)).card by omega)
    exact ⟨(row W r).1,A i,mem_image_of_mem _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  obtain ⟨w,⟨b,hb,pb⟩,ok⟩ := balance R root T Q real (fun e he => ⟨cq e he,sub e he⟩)
  have z := sum_le_sum (s:=S) fun i hi => ok (A i) (mem_image_of_mem A hi)
  rw [sum_comm,sum_comm (s:=S)] at z
  simp only [← mul_sum] at z
  have gt (e : Step m) (he : e ∈ boundary R) :
      (∑ i ∈ S, charge T Q (A i) e) < ∑ i ∈ S, claim T Q (A i) e :=
    unpaid (cq e he) (row e.1 (mem_filter.mp he).2.1).2.2.1 (overs e he)
  exact z.not_gt (sum_lt_sum (fun e he => Nat.mul_le_mul_left _ (gt e he).le)
    ⟨b,hb,Nat.mul_lt_mul_of_pos_left (gt b hb) pb⟩)
