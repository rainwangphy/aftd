import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidNearQuota
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrBatchObstruction
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrBatchDonors
import AFTD.Kb.GameTheoryEconomics.EjrBatchExtend
import AFTD.Kb.GameTheoryEconomics.EjrBatchCeiling
import AFTD.Kb.GameTheoryEconomics.EjrBatchGrowth
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrBatchPaidAlternative
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidMergeOffers
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidMarkOffer
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_average_marks

Topic: social_choice   Node: dab10b03f04a

Provenance: helper lemma. OP-22, IN-3649. AFTD campaign on arithmetic prices for two nested committees in arXiv:2007.01795 Section 7.1 Question 2. This is the average bound needed for the initialization cost in the moving cutoff argument. See margin.md in the campaign folder and experiment 95706.

Give every voter mass a/n. Let t≥4 and let F be demands of mass at least 1+1/t in S, with seeds D in S. Activity means that charging one on seeds and (t−1)/t on fresh voters yields less than one. Suppose a disjoint subfamily B of active demands meets every active demand G on some member H whose fresh mass is at least that of G. If the sum on B of fresh excesses over one is at most the number of marks divided by 10^14 t², a prepaid scheme exists. When there are no active demands, B may be empty.
-/

namespace EJRAverage
open scoped Classical
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 2000000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B R I J P Q : Finset (Finset (Fin n))}

lemma totalSmall
    (sm : ∀ G ∈ Q, 10000000000*t*t*((G \ D).card*a-n) ≤ n) :
    10000000000*t*t*surplus D Q a ≤ Q.card*n := by
  have z := sum_le_sum (s:=Q) (fun G g => sm G g)
  rw [← mul_sum,sum_const,smul_eq_mul] at z
  exact z

lemma traceCost {j : ℕ} (sub : Q ⊆ rems F D R I a t) (count : Q.card ≤ 43*j)
    (sm : ∀ G ∈ rems F D R I a t, 10000000000*t*t*((G \ D).card*a-n) ≤ n) :
    6000*t*t*(zone (R ∪ I) ∩ zone Q).card*a ≤ j*n := by
  have le : zone (R ∪ I) ∩ zone Q ⊆ Q.biUnion (fun G => G ∩ fv D R) := by
    intro i h
    obtain ⟨i1,i2⟩ := mem_inter.mp h
    obtain ⟨G,g,x⟩ := here.mp i2
    obtain ⟨_,d,e,_⟩ := mem_filter.mp (sub g)
    rw [joint] at i1
    have m := (mem_union.mp i1).resolve_right (disjoint_left.mp d x)
    have y : i ∉ D := fun z => disjoint_left.mp e x (mem_inter.mpr ⟨z,m⟩)
    refine mem_biUnion.mpr ⟨G,g,mem_inter.mpr ⟨x,?_⟩⟩
    rw [zone_eq]
    exact mem_sdiff.mpr ⟨m,y⟩
  have z : (zone (R ∪ I) ∩ zone Q).card*a ≤ 1000*surplus D Q a := by
    refine (Nat.mul_le_mul_right a ((card_le_card le).trans card_biUnion_le)).trans ?_
    rw [sum_mul,surplus,mul_sum]
    exact sum_le_sum (fun G g => (mem_filter.mp (sub g)).2.2.2.2.le)
  have l := totalSmall (Q:=Q) (fun G g => sm G (sub g))
  linarith only [l,Nat.mul_le_mul_left (6000*t*t) z,Nat.mul_le_mul_right n count,Nat.zero_le (j*n)]

lemma accounting (hn : 0<n) (_ht : 4≤t)
    (sum : 100000000000000*t*t*surplus D B a ≤ B.card*n)
    (sub : I ⊆ B) (len : R.card+I.card=B.card)
    (hi : ∀ G ∈ I, n < 10000000000*t*t*((G \ D).card*a-n)) :
    9999*I.card ≤ R.card := by
  have u : ∑ _G ∈ I, n ≤ ∑ G ∈ I, 10000000000*t*t*((G \ D).card*a-n) :=
    sum_le_sum fun G g => (hi G g).le
  rw [sum_const,smul_eq_mul,← mul_sum] at u
  have s : surplus D I a ≤ surplus D B a := sum_le_sum_of_subset sub
  have p : 10000*I.card ≤ B.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    unfold surplus at *
    linarith only [sum,u,Nat.mul_le_mul_left (100000000000000*t*t) s]
  omega

lemma paidBoth (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (sub : R ∪ I ⊆ F) (di : Disjoint R I)
    (pair : ∀ G ∈ R ∪ I, ∀ H ∈ R ∪ I, G ≠ H → Disjoint G H)
    (ac : ∀ G ∈ R ∪ I, active D a t G)
    (small : 10000000000*t*t*surplus D R a ≤ R.card*n)
    (sm : ∀ G ∈ rems F D R I a t, 10000000000*t*t*((G \ D).card*a-n) ≤ n)
    (few : 9999*I.card ≤ R.card) :
    possible S D F a t := by
  have jf : rems F D R I a t ⊆ F := filter_subset _ _
  have both : ∀ G ∈ F, G ∈ F \ rems F D R I a t ∨ G ∈ rems F D R I a t := by
    intro G g
    by_cases x : G ∈ rems F D R I a t
    · exact .inr x
    exact .inl (mem_sdiff.mpr ⟨g,x⟩)
  have jfAc : ∀ G ∈ rems F D R I a t, active D a t G :=
    fun _ g => (mem_filter.mp g).2.2.2.1
  obtain ⟨P,Q,j,qj,c,u⟩ := ejr_batch_paid_alternative hn ht ds h jf jfAc sm R.card
  have z := traceCost qj c sm
  rcases u with ⟨v,o⟩|⟨v,rfl,o⟩
  · have m := ejr_prepaid_mark_offer ht ds h sub di pair ac small 0 (.inl rfl)
    simp only [zero_mul] at m
    refine ejr_prepaid_merge_offers ht ds h both m o ?_ ?_
    · obtain ⟨L,M,c',r',_,pq,_⟩ := o
      rw [zone_eq,zone_eq]
      refine disjoint_left.mpr ?_
      intro i x y
      obtain ⟨G,g,v'⟩ := here.mp (mem_sdiff.mp y).1
      exact disjoint_left.mp (mem_filter.mp (qj (pq g))).2.1 v' (mem_sdiff.mp x).1
    linarith only [z,Nat.mul_le_mul_right n few,Nat.mul_le_mul_right n v.le,Nat.zero_le (j*n)]
  · have m := ejr_prepaid_mark_offer ht ds h sub di pair ac small 1 (.inr rfl)
    simp only [if_neg (by decide : (1:ℕ)≠0),one_mul] at m
    refine ejr_prepaid_merge_offers ht ds h both m o (by simp [fv]) ?_
    linarith only [z,Nat.mul_le_mul_right n few,Nat.mul_le_mul_right n v,Nat.zero_le (R.card*n)]

end EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree EJRAverage
set_option maxHeartbeats 2000000
open scoped Classical

theorem ejr_prepaid_average_marks :
  ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
  ∀ (S D : Finset (Fin n)) (F B : Finset (Finset (Fin n))), D ⊆ S →
    (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
    (∀ H ∈ B, H ∈ F ∧ EJRBatch.active D a t H) →
    (∀ H ∈ B, ∀ J ∈ B, H ≠ J → Disjoint H J) →
    (∀ G ∈ F, EJRBatch.active D a t G → ∃ H ∈ B, ¬Disjoint G H ∧
      (G \ D).card ≤ (H \ D).card) →
    100000000000000*t*t*(∑ H ∈ B, ((H \ D).card*a-n)) ≤ B.card*n →
    EJRStrip.possible S D F a t := by
  intro n a t hn _ha ht S D F B ds h act pair dom avg
  let I := B.filter (fun G => n < 10000000000*t*t*((G \ D).card*a-n))
  let R := B \ I
  have ib : I ⊆ B := filter_subset _ _
  have eq : R ∪ I=B := sdiff_union_of_subset ib
  have di : Disjoint R I := sdiff_disjoint
  have low (G) (g : G ∈ R) : 10000000000*t*t*((G \ D).card*a-n) ≤ n := by
    obtain ⟨x,y⟩ := mem_sdiff.mp g
    exact le_of_not_gt fun z => y (mem_filter.mpr ⟨x,z⟩)
  have lose := accounting (R:=R) (D:=D) (a:=a) (t:=t) hn ht avg ib
    ((card_union_of_disjoint di).symm.trans (congrArg Finset.card eq))
    (fun G g => (mem_filter.mp g).2)
  have small : ∀ G ∈ rems F D R I a t, 10000000000*t*t*((G \ D).card*a-n) ≤ n := by
    intro G g
    obtain ⟨f,d,_,u,_⟩ := mem_filter.mp g
    obtain ⟨H,k,x,y⟩ := dom G f u
    have m : H ∈ R := mem_sdiff.mpr ⟨k,fun i => x (Disjoint.mono_right (EJRBatch.trim i) d)⟩
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_right a y) n)).trans (low H m)
  apply paidBoth hn ht ds h _ di _ _ (totalSmall low) small lose
  · rw [eq]
    exact fun G g => (act G g).1
  · rw [eq]
    exact pair
  rw [eq]
  exact fun G g => (act G g).2
