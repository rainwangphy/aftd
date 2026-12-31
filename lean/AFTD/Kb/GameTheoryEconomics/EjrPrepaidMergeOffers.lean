import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidNearQuota
import AFTD.Kb.GameTheoryEconomics.EjrBatchObstruction
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrBatchDonors
import AFTD.Kb.GameTheoryEconomics.EjrBatchExtend
import AFTD.Kb.GameTheoryEconomics.EjrBatchCeiling
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrBatchGrowth
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrBatchPaidAlternative
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_merge_offers

Topic: social_choice   Node: a13f6f15b094

Provenance: helper lemma. OP-22, IN-3649. AFTD price condition for nested committees, arXiv:2007.01795 Section 7.1 Question 2. See the argument in margin.md and the tests in 95706. Use the maximum price at a common scale. Keep the unique relevant credit outside the overlap and charge both credits in full on the overlap.

Measure voter mass in units a/n and take integer t≥4, seeds D in S and demands F in S of mass at least 1+1/t. An offer on a subfamily J satisfies both endpoint bounds on S and the fee or witness condition on J. Its prices are at least baseline and revert to baseline with no net earnings outside a stated support union. A margin unit is 1/(1000t) of a quota. Two offers covering F together can be combined if their promoted fresh sets are disjoint and their total margin in these units is at least 6000t² times the mass shared by the support unions.
-/

namespace EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 2000000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B R I J P Q : Finset (Finset (Fin n))}

lemma glueRest (sub : P ⊆ A) (i : Fin n) :
    jr (rest S D A) i ≤ jr (rest S D P) i := by
  have inc : rest S D A ⊆ rest S D P := by
    intro k hk
    obtain ⟨s,hk⟩ := mem_sdiff.mp hk
    exact mem_sdiff.mpr ⟨s,fun e => hk (bigger sub e)⟩
  by_cases m : i ∈ rest S D A
  · simp [jr,m,inc m]
  simp [jr,m]

lemma glueScale {K c r t u v h b : ℕ} (d : ℕ)
    (cp : c≤K) (lo : r≤K*(1+h))
    (up : r+c*(t+1-h-u)+K*u ≤ K*(1+t)) (hb : h≤b) (vu : v≤u) :
    c*d ≤ K*d ∧ r*d ≤ K*d*(1+b) ∧
      r*d+c*d*(t+1-b-v)+K*d*v ≤ K*d*(1+t) := by
  obtain ⟨x,y⟩ := EJRStrip.local_mono cp lo up hb vu
  refine ⟨Nat.mul_le_mul_right d cp,?_,?_⟩
  · linarith only [Nat.mul_le_mul_right d x]
  linarith only [Nat.mul_le_mul_right d y]

lemma glueZero {K c t h u : ℕ} (cp : c ≤ K) (hu : u ≤ 1) :
    c ≤ K ∧ 0 ≤ K*(1+h) ∧
      0+c*(t+1-h-u)+K*u ≤ K*(1+t) := by
  refine ⟨cp,Nat.zero_le _,?_⟩
  rw [zero_add]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ cp) (le_refl _)).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

lemma glueDominates {L X d c b : ℕ}
    (lo : (t-1)*L+L*d ≤ c) (eq : b=(t-1)*X+X*d) :
    b*L ≤ c*X := by
  rw [eq]
  linarith only [Nat.mul_le_mul_right X lo]

lemma glueCash {L X w l w' l' m m' r r' v q s d : ℕ} (ht : 4 ≤ t)
    (hx : 1000*(t*L)*(m*n+(d+s)*a)+L*w*n ≤ 1000*r*a+L*l*n)
    (hy : 1000*(t*X)*(m'*n+(d+s)*a)+X*w'*n ≤ 1000*r'*a+X*l'*n)
    (pay : (l+l')*n+6000*t*t*q*a ≤ (w+w')*n)
    (charge : r*X+r'*L ≤ v+t*L*X*(s+d)+2*(t*L*X)*(1+t)*q) :
    t*L*X*((m+m')*n+(d+s)*a) ≤ v*a := by
  have cheap : 2000*(1+t) ≤ 6000*t := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000 by decide)
  linarith only [Nat.mul_le_mul_right X hx, Nat.mul_le_mul_right L hy,
    Nat.mul_le_mul_right (L*X) pay, Nat.mul_le_mul_right (1000*a) charge,
    Nat.mul_le_mul_right (t*L*X*q*a) cheap]
end EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree EJRAverage
open scoped Classical
set_option maxHeartbeats 2000000

theorem ejr_prepaid_merge_offers {n a t : ℕ} {S D : Finset (Fin n)} {F J P Q : Finset (Finset (Fin n))}
    {P' Q' J' : Finset (Finset (Fin n))} {w l w' l' : ℕ}
    (ht : 4≤t) (ds : D ⊆ S) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (j : ∀ G ∈ F, G ∈ J ∨ G ∈ J')
    (x : offer S D F J P Q a t w l) (y : offer S D F J' P' Q' a t w' l')
    (dis : Disjoint (fv D P) (fv D P'))
    (pay : (l+l')*n+6000*t*t*(zone Q ∩ zone Q').card*a ≤ (w+w')*n) :
    possible S D F a t := by
  obtain ⟨L,M,c,r,pos,pq,qf,aff,ins,pm,loc,base,lo,cash,fee⟩ := x
  obtain ⟨X,N,b,s,pos',pq',qf',aff',ins',pm',loc',base',lo',cash',fee'⟩ := y
  let price (i : Fin n) := max (c i*X) (b i*L)
  let credit (i : Fin n) := if i ∈ zone Q' then
      (if i ∈ zone Q then 0 else s i*L) else r i*X
  have sub : P ∪ P' ⊆ F := union_subset (pq.trans qf) (pq'.trans qf')
  have funds : afford S D a (P ∪ P') := by
    apply (EJRBatch.cost (covered h sub)).mpr
    have eq : fv D (P ∪ P') = fv D P ∪ fv D P' := by
      simp [fv,union_biUnion]
    rw [eq,card_union_of_disjoint dis]
    refine (Nat.mul_le_mul_right n (card_union_le P P')).trans ?_
    rw [add_mul,add_mul]
    exact Nat.add_le_add aff aff'
  have hm (i : Fin n) : initial D M i ≤ initial D (M++N) i := by
    simp only [initial,plus]
    omega
  have hn (i : Fin n) : initial D N i ≤ initial D (M++N) i := by
    simp only [initial,plus]
    omega
  refine ⟨P ∪ P',t*L*X,M++N,price,credit,
    Nat.mul_pos (Nat.mul_pos (show 0<t by omega) pos) pos',sub,funds,?_,?_,?_,?_,?_⟩
  · intro G g
    rcases List.mem_append.mp g with v|v
    · exact qf (ins G v)
    exact qf' (ins' G v)
  · intro G g
    exact List.mem_append.mpr ((mem_union.mp g).imp (pm G) (pm' G))
  · intro i hi
    obtain ⟨cx,rx,ux⟩ := loc i hi
    obtain ⟨cy,ry,uy⟩ := loc' i hi
    dsimp only [price,credit]
    by_cases iy : i ∈ zone Q'
    · by_cases ix : i ∈ zone Q
      · rw [if_pos iy,if_pos ix]
        apply glueZero
        · apply max_le
          · exact Nat.mul_le_mul_right _ cx
          rw [mul_right_comm t L X]
          exact Nat.mul_le_mul_right _ cy
        unfold jr
        split <;> omega
      rw [if_pos iy,if_neg ix,max_eq_right (glueDominates (lo' i hi) (base i hi ix).1),
        mul_right_comm t L X]
      exact glueScale L cy ry uy (hn i)
        (glueRest (S:=S) (D:=D) (show P' ⊆ P ∪ P' from subset_union_right) i)
    rw [if_neg iy,max_eq_left (glueDominates (lo i hi) (base' i hi iy).1)]
    exact glueScale X cx rx ux (hm i)
      (glueRest (S:=S) (D:=D) (show P ⊆ P ∪ P' from subset_union_left) i)
  · have zs : zone Q ∩ zone Q' ⊆ S := inter_subset_left.trans (covered h qf)
    have cmp (i : Fin n) (hi : i ∈ S) :
        r i*X+s i*L ≤ credit i+t*L*X*(1+jr D i)+
            2*(t*L*X)*(1+t)*jr (zone Q ∩ zone Q') i := by
      by_cases iy : i ∈ zone Q'
      · by_cases ix : i ∈ zone Q
        · have eq : jr (zone Q ∩ zone Q') i = 1 := by simp [jr,ix,iy]
          have ar : r i ≤ t*L*(1+t) :=
            (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (loc i hi).2.2)
          have as' : s i ≤ t*X*(1+t) :=
            (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (loc' i hi).2.2)
          simp only [credit,if_pos iy,if_pos ix,eq,mul_one,zero_add]
          calc
            _ ≤ 2*(t*L*X)*(1+t) := by
              linarith only [Nat.mul_le_mul_right X ar,Nat.mul_le_mul_right L as']
            _ ≤ _ := Nat.le_add_left _ _
        have eq : jr (zone Q ∩ zone Q') i = 0 := by simp [jr,ix]
        simp only [credit,if_pos iy,if_neg ix,eq,mul_zero,add_zero,(base i hi ix).2]
        exact le_of_eq (by ring)
      have eq : jr (zone Q ∩ zone Q') i = 0 := by simp [jr,iy]
      simp only [credit,if_neg iy,eq,mul_zero,add_zero,(base' i hi iy).2]
      exact le_of_eq (by ring)
    have tot := Finset.sum_le_sum cmp
    simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,smul_eq_mul,mul_one,
      sumJ ds,sumJ zs] at tot
    rw [List.length_append]
    exact glueCash ht cash cash' pay tot
  intro G g low
  rcases j G g with v|v
  · have paid := fee G v (fun i ig => (hm i).trans (low i ig))
    have raised : (∑ i ∈ G, c i)*X ≤ ∑ i ∈ G, price i := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => le_max_left _ _
    linarith only [Nat.mul_le_mul_right X paid,Nat.mul_le_mul_right a raised]
  have paid := fee' G v (fun i ig => (hn i).trans (low i ig))
  have raised : (∑ i ∈ G, b i)*L ≤ ∑ i ∈ G, price i := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => le_max_right _ _
  linarith only [Nat.mul_le_mul_right L paid,Nat.mul_le_mul_right a raised]
