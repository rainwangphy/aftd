import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRoundTestSize
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidRoundTest
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveBallotCore
import AFTD.Kb.GameTheoryEconomics.EjrEarlySeedChoice
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrFinishReservedPair
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_rounded_pair

Topic: social_choice   Node: 0477499cac93

Provenance: original. Related work: OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Fix early representatives down to level two. Apply the arithmetic prepaid test to the supports qualifying late for t+1. The adaptive purchase reduction and reserve completion give both committees. See experiment 95807 for cases outside the quadratic bound.

Let n>0 and t≥4. Suppose the committee sizes are a and ta, at most the candidate count, and no group qualifies at size ta for t+2 seats. Nested EJR committees exist if 2n²≤2n(ta)+(ta)². Alternatively take g the ceiling of (t+1)n/(ta) and s one plus the floor of (gta−(t+1)n)/a, when a>0. It also suffices that (2n+(t−1)a) times the positive part of tn−((t−1)g+s)a is at most na.
-/

open EJRAtom Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_rounded_pair {n m a t : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0<n) (ht : 4≤t) (tm : t*a ≤ m)
    (cap : ∀ G, ¬is_ejr_cohesive_group A (t*a) (t+2) G)
    (test : 2*n*n ≤ 2*n*(t*a)+(t*a)*(t*a) ∨ ∃ g s, cell n a t g s ∧
      (2*n+(t-1)*a)*(t*n-((t-1)*g*a+s*a)) ≤ n*a) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A (t*a) V := by
  classical
  obtain ⟨B,D,_,bd,double,hit⟩ := ejr_early_seed_choice A hn a univ
  let F := univ.filter (is_ejr_cohesive_group A (t*a) (t+1))
  have good : ∀ H ∈ F, is_ejr_cohesive_group A (t*a) (t+1) H := fun _ h => (mem_filter.mp h).2
  have u : roundTest n a t := by
    rcases test with size|⟨g,s,c,p⟩
    · exact ejr_round_test_size ht size
    exact (EJRAtom.first c).mpr p
  obtain ⟨P,K,M,c,r,z⟩ := ejr_prepaid_round_test hn ht (subset_univ D) (F:=F)
    (fun G g => ⟨subset_univ _,(good G g).1⟩) u
  have act : ∀ G ∈ F, G ⊆ univ ∧ G.Nonempty := by
    intro G g
    exact ⟨subset_univ _,card_pos.mp (Nat.pos_of_mul_pos_right
      ((Nat.mul_pos (Nat.succ_pos t) hn).trans_le (good G g).1))⟩
  have cover : ∀ l, t < l → ∀ G ⊆ (univ : Finset (Fin n)), is_ejr_cohesive_group A (t*a) l G →
      (∀ i ∈ G, (A i ∩ B).card < l) →
      l ≤ t+1 ∧ ∃ H ∈ F, ∀ j ∈ H, ∃ i ∈ G, A j ⊆ A i := by
    intro l big G _ cg _
    have top : l≤t+1 := by
      by_contra! w
      have le : t+2 ≤ l := by omega
      exact cap G ⟨(Nat.mul_le_mul_right _ le).trans cg.1, le.trans cg.2⟩
    have eq : l=t+1 := by omega
    subst l
    exact ⟨le_rfl,G,mem_filter.mpr ⟨mem_univ _,cg⟩,fun i ig => ⟨i,ig,Subset.rfl⟩⟩
  obtain ⟨U,V,uv,uc,vc,early,high⟩ := ejr_adaptive_ballot_core A hn univ D B
    (subset_univ D) bd double (fun l h G sub cg => by
      obtain ⟨i,m,_,q⟩ := (hit l h G sub cg).2
      exact ⟨i,m,q⟩)
    F (fun H h => (good H h).2) cover ⟨P,ejr_prepaid_adaptive act z⟩
  have le : a ≤ t*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ t by omega)
  exact ejr_finish_reserved_pair A hn le tm U V uv uc vc early high
