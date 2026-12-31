import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDisjointDeficits
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveBallotCore
import AFTD.Kb.GameTheoryEconomics.EjrFinishReservedPair
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_high_representative_pair

Topic: social_choice   Node: 36aa07140c55

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Use the absence of disjoint deficits to obtain a prepaid scheme. Apply ejr_prepaid_adaptive to this one representative family and use ballot inclusion to transfer the guarantees before completing lower demands.

Consider committee sizes a and ta with t at least four, ta at most the candidate count and n positive voters, each of mass a/n. Suppose a set B meets all early EJR requirements above level one, and costs at most the mass of voters D who each approve at least two of its members. Take a family F of groups qualifying at the later size for t+1 seats. Every late requirement above t still unmet by B on a group G must have level at most t+1 and have some H in F with every ballot on H included in some ballot on G. Among the groups of F with more than a quota outside D and t times their mass strictly less than t+1 plus their mass inside D, assume any two intersect. Then a size-a EJR committee can be nested in a size-ta EJR committee.
-/

open EJRExchange EJRPrepaid EJRStrip Finset
set_option maxHeartbeats 1000000

theorem ejr_high_representative_pair {n m a t : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ht : 4 ≤ t) (tm : t*a ≤ m)
    (D : Finset (Fin n)) (B : Finset (Fin m)) (bd : B.card*n ≤ D.card*a)
    (double : ∀ i ∈ D, 2 ≤ (A i ∩ B).card)
    (pairs : ∀ r, 2 ≤ r → ∀ G, is_ejr_cohesive_group A a r G →
      ∃ i ∈ G, r ≤ (A i ∩ B).card)
    (F : Finset (Finset (Fin n)))
    (good : ∀ H ∈ F, is_ejr_cohesive_group A (t*a) (t+1) H)
    (cover : ∀ r, t < r → ∀ G, is_ejr_cohesive_group A (t*a) r G →
      (∀ i ∈ G, (A i ∩ B).card < r) →
      r ≤ t+1 ∧ ∃ H ∈ F, ∀ j ∈ H, ∃ i ∈ G, A j ⊆ A i)
    (meet : ∀ H ∈ F, ∀ J ∈ F, short D a t H → short D a t J → ¬Disjoint J H) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A (t*a) V := by
  have havePrice : possible univ D F a t := by
    by_contra no
    obtain ⟨H,f,J,j,x,y,d⟩ := ejr_prepaid_disjoint_deficits hn ht (subset_univ D)
      (fun G g => ⟨subset_univ _,(good G g).1⟩) no
    exact meet H f J j x y d
  obtain ⟨P,K,M,c,r,z⟩ := havePrice
  have act : ∀ G ∈ F, G ⊆ univ ∧ G.Nonempty := by
    intro G g
    exact ⟨subset_univ _,card_pos.mp (Nat.pos_of_mul_pos_right
      ((Nat.mul_pos (Nat.succ_pos t) hn).trans_le (good G g).1))⟩
  obtain ⟨E,W,ew,ec,wc,early,high⟩ := ejr_adaptive_ballot_core A hn univ D B
    (subset_univ D) bd double (fun l h G _ => pairs l h G)
    F (fun H h => (good H h).2) (fun l h G _ => cover l h G)
    ⟨P,ejr_prepaid_adaptive act z⟩
  have le : a ≤ t*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ t by omega)
  exact ejr_finish_reserved_pair A hn le tm E W ew ec wc early high
