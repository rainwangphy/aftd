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

/-!
# ejr_prepaid_mark_offer

Topic: social_choice   Node: 93a578358bf1

Provenance: helper lemma. OP-22, IN-3649. AFTD price condition for nested committees, arXiv:2007.01795 Section 7.1 Question 2. See the argument in margin.md and the tests in 95706. Add 1/(1000t) to fresh prices in R. Sum the exact payment for disjoint partial marks, using the full-purchase cap on I.

Measure voter mass in units a/n and take integer t≥4, seeds D in S and demands F in S of mass at least 1+1/t. An offer on a subfamily J satisfies both endpoint bounds on S and the fee or witness condition on J. Its prices are at least baseline and revert to baseline with no net earnings outside a stated support union. A margin unit is 1/(1000t) of a quota. Let R and I be disjoint families of active demands all pairwise disjoint, with average fresh excess on R at most 1/(10^10 t²). Buy I in full and R partially with optional promotion b. Except on active demands disjoint from I, avoiding the seeds of R and meeting fresh R on less than 1000 times their excess, this gives an offer with guaranteed margin (998b−2)|R|−1000|I|.
-/

namespace EJRAverage
open scoped Classical
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 2000000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B R I J P Q : Finset (Finset (Fin n))}

private lemma markAmounts (ht : 4≤t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : B ⊆ F) (d : ∀ G ∈ B, ∀ H ∈ B, G ≠ H → Disjoint G H)
    (ac : ∀ G ∈ B, active D a t G) :
    (t+1)*n*B.card ≤ t*((zone B).card*a) ∧
    B.card*n + surplus D B a = (fv D B).card*a := by
  constructor
  · have z : (zone B).card = ∑ G ∈ B, G.card := by
      unfold zone
      apply Finset.card_biUnion
      intro G g H j e
      exact d G g H j e
    have y := sum_le_sum (s:=B) (fun G g => (h G (f g)).2)
    rw [sum_const,smul_eq_mul,← sum_mul,← z] at y
    linarith only [y]
  have fresh : (fv D B).card = ∑ G ∈ B, (G \ D).card := by
    unfold fv
    apply Finset.card_biUnion
    intro G g H j e
    exact disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (d G g H j e) (mem_sdiff.mp x).1 (mem_sdiff.mp y).1
  have z : ovr D B a = 0 := by rw [ovr,← sum_mul,fresh,Nat.sub_self]
  have big : ∀ G ∈ B, n < (G \ D).card*a := fun G g =>
    EJRBatch.large ht (h G (f g)).2 (ac G g)
  rw [sx big,z,add_zero]

private lemma markCost {s d k m b u v x y z p w : ℕ} (ht : 4≤t)
    (rr : (t+1)*n*k ≤ t*(u*a)) (ii : (t+1)*n*m ≤ t*(v*a))
    (fr : k*n+p = x*a) (fi : m*n ≤ y*a) (fa : b*k*n ≤ z*a)
    (small : 10000000000*t*t*p ≤ k*n)
    (total : t*1000*(s+d+(t-1)*u) + 999*z + t*1000*((t-1)*v+y) ≤
      w + ((t-1)*1000+1)*x) :
    1000*(t*1000)*(((t-1)*k+(t+1)*m)*n+(d+s)*a)+1000*(b*998*k)*n ≤
      1000*w*a+1000*(2*k+1000*m)*n := by
  have step : t-1+1=t := by omega
  have bound : (t-1)*1000+1 ≤ 10000000000*t*t := by
    linarith only [step,ht,Nat.mul_le_mul_left t (show 1≤t by omega)]
  have adj : ((t-1)*1000+1)*x*a ≤ ((t-1)*1000+1)*(k*n)+k*n := by
    rw [mul_assoc _ x a,← fr,mul_add]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right p bound).trans small) _
  linarith only [Nat.mul_le_mul_right a total,
    Nat.mul_le_mul_left (t-1) rr,Nat.mul_le_mul_left (t-1) ii,
    Nat.mul_le_mul_left t fi,fa,adj,Nat.zero_le (b*k*n),
    congrArg (fun c => c*(t+1)*m*n) step]

private lemma markSum (ht : 4≤t) (ds : D ⊆ S) (ar : A ⊆ R)
    (rs : zone R ⊆ S) (isub : zone I ⊆ S) (dis : Disjoint (zone R) (zone I)) :
    t*1000*(S.card+D.card+(t-1)*(zone R).card) + 999*(fv D A).card +
        t*1000*((t-1)*(zone I).card+(fv D I).card) ≤
      (∑ i ∈ S, if i ∈ zone I then t*1000*(1+t) else EJRBatch.credit D A R t 1000 1 i) +
        ((t-1)*1000+1)*(fv D R).card := by
  have fa : fv D A ⊆ S := by
    rw [zone_eq]
    exact sdiff_subset.trans ((bigger ar).trans rs)
  have fr : fv D R ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans rs
  have fi : fv D I ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans isub
  have total :
      (∑ i ∈ S, (t*1000*(1+jr D i+(t-1)*jr (zone R) i) + 999*jr (fv D A) i +
        t*1000*((t-1)*jr (zone I) i+jr (fv D I) i))) ≤
      (∑ i ∈ S, if i ∈ zone I then t*1000*(1+t) else EJRBatch.credit D A R t 1000 1 i) +
        ∑ i ∈ S, ((t-1)*1000+1)*jr (fv D R) i := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ zone I
    · have hr : i ∉ zone R := fun x => disjoint_left.mp dis x hi
      have ha : i ∉ zone A := fun x => hr (bigger ar x)
      by_cases hd : i ∈ D <;>
        simp [jr,zone_eq,hi,hr,ha,hd] <;>
        linarith only [congrArg (fun c => t*1000*c) (show t-1+1=t by omega)]
    have zi : jr (zone I) i = 0 := by simp [jr,hi]
    have yi : jr (fv D I) i = 0 := by simp [jr,zone_eq,hi]
    simp only [zi,yi,mul_zero,add_zero,if_neg hi,EJRBatch.credit,show 1000-1=999 by omega]
    omega
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,
    sumJ ds,sumJ rs,sumJ isub,sumJ fa,sumJ fr,sumJ fi] at total
  exact total
end EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree EJRAverage
open scoped Classical
set_option maxHeartbeats 2000000

theorem ejr_prepaid_mark_offer {n a t : ℕ} {S D : Finset (Fin n)} {F R I : Finset (Finset (Fin n))}
    (ht : 4≤t) (ds : D ⊆ S) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (sub : R ∪ I ⊆ F) (di : Disjoint R I)
    (pair : ∀ G ∈ R ∪ I, ∀ H ∈ R ∪ I, G ≠ H → Disjoint G H)
    (ac : ∀ G ∈ R ∪ I, active D a t G)
    (small : 10000000000*t*t*surplus D R a ≤ R.card*n)
    (b : ℕ) (hb : b=0 ∨ b=1) :
    offer S D F (F \ rems F D R I a t) (if b=0 then I else R ∪ I) (R ∪ I) a t
      (b*998*R.card) (2*R.card+1000*I.card) := by
  let A : Finset (Finset (Fin n)) := if b=0 then ∅ else R
  let P := if b=0 then I else R ∪ I
  have ar : A ⊆ R := by by_cases e : b=0 <;> simp [A,e]
  have pa : P = A ∪ I := by by_cases e : b=0 <;> simp [A,P,e]
  have ba : A.card = b*R.card := by rcases hb with e|e <;> simp [A,e]
  have pq : P ⊆ R ∪ I := by rw [pa]; exact union_subset_union ar Subset.rfl
  have ip : I ⊆ P := by rw [pa]; exact subset_union_right
  have data (B : Finset (Finset (Fin n))) (s : B ⊆ R ∪ I) :
      (t+1)*n*B.card ≤ t*((zone B).card*a) ∧
      B.card*n + surplus D B a = (fv D B).card*a :=
    markAmounts ht h (s.trans sub) (fun G g H j => pair G (s g) H (s j))
      (fun G g => ac G (s g))
  have paid (B : Finset (Finset (Fin n))) (s : B ⊆ R ∪ I) :
      B.card*n ≤ (fv D B).card*a := by
    rw [← (data B s).2]
    exact Nat.le_add_right _ _
  have dis : Disjoint (zone R) (zone I) := by
    apply disjoint_left.mpr
    intro i x y
    obtain ⟨G,g,ig⟩ := here.mp x
    obtain ⟨H,j,ih⟩ := here.mp y
    have ne : G ≠ H := by
      intro e
      subst H
      exact disjoint_left.mp di g j
    exact disjoint_left.mp (pair G (mem_union_left _ g) H (mem_union_right _ j) ne) ig ih
  let M := copies R.toList (t-1) ++ copies I.toList (t+1)
  let r := fun i => if i ∈ zone I then t*1000*(1+t) else EJRBatch.credit D A R t 1000 1 i
  have memM (G : Finset (Fin n)) : G ∈ M ↔ G ∈ R ∪ I := by
    simp only [M,List.mem_append,EJRThree.mem,Finset.mem_toList,mem_union,
      show 0<t-1 by omega,show 0<t+1 by omega,true_and]
  have hit (i : Fin n) (g : i ∈ zone I) : t+1 ≤ initial D M i := by
    have y := Nat.mul_le_mul_left (t+1) (occ.mp g)
    unfold M
    rw [initial,plus,often,often]
    omega
  have seed (i : Fin n) (g : i ∈ D ∩ zone R) : t+1 ≤ initial D M i := by
    have y := Nat.mul_le_mul_left (t-1) (occ.mp (mem_inter.mp g).2)
    unfold M
    rw [initial,bonus,if_pos (mem_inter.mp g).1,plus,often,often]
    omega
  refine ⟨1000,M,EJRBatch.bill D R t 1000 1,r,by omega,pq,sub,paid P pq,
    fun G g => (memM G).mp g,fun G g => (memM G).mpr (pq g),?_,?_,?_,?_,?_⟩
  · intro i si
    change EJRBatch.bill D R t 1000 1 i ≤ t*1000 ∧
      r i ≤ t*1000*(1+initial D M i) ∧
      r i + EJRBatch.bill D R t 1000 1 i*(t+1-initial D M i-jr (rest S D P) i) +
        t*1000*jr (rest S D P) i ≤ t*1000*(1+t)
    have z := EJRBatch.cash (D:=D) (L:=1000) (q:=1) ht (by omega) ar si
    have e (B : Finset (Finset (Fin n))) : rest S D B = (S \ D) \ zone B := rfl
    by_cases hi : i ∈ zone I
    · have u : jr (rest S D P) i = 0 := by simp [jr,e,bigger ip hi]
      have h1 := hit i hi
      have h2 : t+1-initial D M i = 0 := by omega
      refine ⟨z.1,?_,?_⟩
      · simp only [r,if_pos hi]
        exact Nat.mul_le_mul_left _ (by omega)
      simp [r,hi,u,h2]
    have u : jr (rest S D P) i = jr (rest S D A) i := by
      simp [jr,e,pa,joint,hi]
    have lower : initial D (copies R.toList (t-1)) i ≤ initial D M i := by
      unfold M
      rw [initial,initial,plus]
      omega
    have er : r i = EJRBatch.credit D A R t 1000 1 i := if_neg hi
    rw [er]
    exact ⟨z.1,EJRStrip.local_mono z.1 z.2.1 z.2.2 lower u.le⟩
  · intro i _ hx
    rw [joint] at hx
    have hr : i ∉ zone R := fun g => hx (mem_union_left _ g)
    have hi : i ∉ zone I := fun g => hx (mem_union_right _ g)
    have ha : i ∉ zone A := fun g => hr (bigger ar g)
    simp [r,EJRBatch.bill,EJRBatch.credit,jr,zone_eq,hr,hi,ha]
  · intro i _
    unfold EJRBatch.bill
    exact Nat.le_add_right _ _
  · have len : M.length = (t-1)*R.card+(t+1)*I.card := by simp [M,long]
    have rs := covered h (show R ⊆ F from subset_union_left.trans sub)
    have isub := covered h (show I ⊆ F from subset_union_right.trans sub)
    have fa := paid A (ar.trans subset_union_left)
    rw [ba] at fa
    have mr := data R subset_union_left
    have mi := data I subset_union_right
    rw [len]
    exact markCost ht mr.1 mi.1 mr.2 (paid I subset_union_right) fa small
      (markSum ht ds ar rs isub dis)
  intro G g unsat
  obtain ⟨gf,no⟩ := mem_sdiff.mp g
  by_contra! cheap
  obtain ⟨act,bad⟩ := EJRBatch.miss ht (h G gf).2 cheap
  simp only [one_mul] at bad
  apply no
  unfold rems
  refine mem_filter.mpr ⟨gf,disjoint_left.mpr ?_,disjoint_left.mpr ?_,act,bad⟩
  · intro i x y
    have := hit i y
    have := unsat i x
    omega
  intro i x y
  have := seed i y
  have := unsat i x
  omega
