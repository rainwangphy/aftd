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
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_paid_alternative

Topic: social_choice   Node: f4a6f9e9548e

Provenance: helper lemma. OP-22, IN-3649. AFTD price condition for nested committees, arXiv:2007.01795 Section 7.1 Question 2. See the argument in margin.md and the tests in 95706. Choose a maximum slack family of size j. Use unpromoted purchases at the small size and otherwise repeat the multiple-prefix argument, retaining a positive margin on all ledgers and limiting the number of distinct supports.

Measure voter mass in units a/n and take integer t≥4, seeds D in S and demands F in S of mass at least 1+1/t. An offer on a subfamily J satisfies both endpoint bounds on S and the fee or witness condition on J. Its prices are at least baseline and revert to baseline with no net earnings outside a stated support union. A margin unit is 1/(1000t) of a quota. Let J consist of active demands of fresh excess at most 1/(10^10 t²). For any r there is an offer on J supported by at most 43j members of J, for some j. Either 4j>r and the guaranteed margin is at least 20j units, or 4j≤r, no promotion is needed and the loss is at most 2000j units.
-/

namespace EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 2000000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B R I J P Q : Finset (Finset (Fin n))}

/-- An offer pays a bonus of win*n/(1000*t) at a cost of loss*n/(1000*t).
F contains demands one can buy. J contains demands covered by the offer.
Covers are either witnessed or paid by a fee. -/
def offer (S D : Finset (Fin n)) (F J P Q : Finset (Finset (Fin n))) (a t win loss : ℕ) : Prop :=
  ∃ (L : ℕ) (M : Blocks n) (c r : Fin n → ℕ),
  0<L ∧ P ⊆ Q ∧ Q ⊆ F ∧ P.card*n ≤ (fv D P).card*a ∧ inside Q M ∧ (∀ G ∈ P, G ∈ M) ∧
    (∀ i ∈ S, let h := initial D M i
              let u := jr (rest S D P) i
              c i≤t*L ∧ r i≤t*L*(1+h) ∧
                r i + c i*(t+1-h-u) + t*L*u ≤ t*L*(1+t)) ∧
    (∀ i ∈ S, i ∉ zone Q → c i=(t-1)*L+L*jr D i ∧ r i=t*L*(1+jr D i)) ∧
    (∀ i ∈ S, (t-1)*L+L*jr D i ≤ c i) ∧
    1000*(t*L)*(M.length*n+(D.card+S.card)*a)+L*win*n ≤ 1000*(∑ i ∈ S, r i)*a+L*loss*n ∧
    ∀ G ∈ J, (∀ i ∈ G, initial D M i ≤ t) → t*L*n ≤ (∑ i ∈ G, c i)*a

open scoped Classical
noncomputable def rems (F : Finset (Finset (Fin n))) (D : Finset (Fin n)) (R I : Finset (Finset (Fin n))) (a t : ℕ) :=
  F.filter fun G => Disjoint G (zone I) ∧ Disjoint G (D ∩ zone R) ∧ active D a t G ∧
   (G ∩ fv D R).card*a < 1000*((G \ D).card*a-n)

end EJRAverage

namespace EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 2000000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B R I J P Q : Finset (Finset (Fin n))}

namespace BigOffer
variable {X p b : ℕ}

def success (S D : Finset (Fin n)) (F A : Finset (Finset (Fin n))) (a t : ℕ) : Prop :=
  ∃ (P Q : Finset (Finset (Fin n))), Q ⊆ F ∧ Q.card ≤ 43*A.card ∧
    offer S D F F P Q a t (20*A.card) 0

lemma ledgerWin {n a t L q : ℕ} {S D : Finset (Fin n)}
    {F A B : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (lp : 0<L) (lq : q≤L) (ab : A ⊆ B) (bf : B ⊆ F) (s : thin D B)
    (paid : A.card*n ≤ (fv D A).card*a)
    (big : ∀ G ∈ B, n < (G \ D).card*a)
    (budget : 1000*(q*(A.card+B.card)*n+t*L*surplus D B a+t*t*L*ovr D B a)+L*(20*A.card)*n ≤
      1000*(L*A.card*n))
    (count : B.card ≤ 43*A.card)
    (fail : ¬ success S D F A a t) :
    ∃ G ∈ F, active D a t G ∧ Disjoint G (D ∩ zone B) ∧
      (∀ i ∈ G, (B.filter fun H => i ∈ H).card ≤ 1) ∧
      q*(G ∩ fv D B).card*a < L*((G \ D).card*a - n) := by
  let M := copies B.toList (t-1)
  have sub := covered h bf
  have money :
      1000*(t*L)*(M.length*n+(D.card+S.card)*a)+L*(20*A.card)*n ≤
        1000*(∑ i ∈ S, credit D A B t L q i)*a+L*0*n := by
    have localSum : (∑ i ∈ S, (t*L*(1+jr D i+(t-1)*jr (zone B) i)+(L-q)*jr (fv D A) i)) ≤
        (∑ i ∈ S, credit D A B t L q i) + ∑ i ∈ S, ((t-1)*L+q)*jr (fv D B) i := by
      rw [← sum_add_distrib]
      exact sum_le_sum (fun i _ => by unfold credit; omega)
    have aSub : fv D A ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans ((bigger ab).trans sub)
    have bs : fv D B ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans sub
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,sumJ ds,sumJ sub,
      sumJ aSub,sumJ bs] at localSum
    have m := ejr_batch_union h bf s
    have x := sx big
    have y : (fv D B).card*a ≤ B.card*n+surplus D B a := by omega
    have l1 : t-1+1=t := by omega
    have l2 : L-q+q=L := by omega
    have len : M.length=(t-1)*B.card := by simp [M,long]
    rw [len]
    linarith only [Nat.mul_le_mul_right a localSum,budget,
      Nat.mul_le_mul_left ((t-1)*L) m,Nat.mul_le_mul_left (L-q) paid,
      Nat.mul_le_mul_left ((t-1)*L+q) y,
      congrArg (fun k => k*L*B.card*n) l1,congrArg (fun k => k*L*ovr D B a*t) l1,
      congrArg (fun k => k*L*surplus D B a) l1,congrArg (fun k => k*A.card*n) l2,
      Nat.zero_le (t*L*ovr D B a),Nat.mul_le_mul_right (surplus D B a) lq]
  have found : ∃ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) ∧
      (∑ i ∈ G, EJRBatch.bill D B t L q i)*a < t*L*n := by
    by_contra! no
    apply fail
    refine ⟨A,B,bf,count,L,M,EJRBatch.bill D B t L q,credit D A B t L q,lp,ab,bf,paid,?_,?_,
      fun _ si => cash ht lq ab si,?_,?_,money,no⟩
    · intro G g
      exact Finset.mem_toList.mp ((EJRThree.mem B.toList (t-1) G).mp g).2
    · exact fun G g => (EJRThree.mem B.toList (t-1) G).mpr ⟨by omega,Finset.mem_toList.mpr (ab g)⟩
    · intro i _ out
      have outside : i ∉ zone A := fun e => out (bigger ab e)
      simp [EJRBatch.bill,credit,jr,zone_eq,out,outside]
    · intro i _
      exact Nat.le_add_right _ _
  obtain ⟨G,g,l,z⟩ := found
  obtain ⟨ac,ineq⟩ := miss ht (h G g).2 z
  refine ⟨G,g,ac,disjoint_left.mpr ?_,?_,ineq⟩
  · intro i ig b
    have y := occ.mp (mem_inter.mp b).2
    have v := l i ig
    rw [initial,bonus,if_pos (mem_inter.mp b).1,often] at v
    have := Nat.mul_le_mul_left (t-1) y
    omega
  intro i ig
  rw [← degFilter]
  have v := l i ig
  rw [initial,often] at v
  by_contra! large
  have := Nat.mul_le_mul_left (t-1) large
  omega

lemma poolWin (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : A∪Q ⊆ F) (s : thin D (A∪Q)) (dis : Disjoint A Q)
    (margin : 1000*(A.card*n+t*t*ovr D (A ∪ Q) a)+20*A.card*n ≤ 1000*(Q.card*n)) :
    1000*t*((t*A.card+Q.card)*n)+20*A.card*n ≤
      1000*t*((t-2)*(zone A).card+(zone (A∪Q)).card)*a := by
  have y := ejr_batch_union h f s
  rw [card_union_of_disjoint dis] at y
  have j : A ⊆ A∪Q := subset_union_left
  have x := ejr_batch_union h (j.trans f) (tin s j)
  have e := Nat.sub_add_cancel (show 2 ≤ t by omega)
  have loss : (t-2)*t*ovr D A a+t*ovr D (A∪Q) a ≤ t*t*ovr D (A∪Q) a := by
    linarith only [Nat.mul_le_mul_left ((t-2)*t) (ov_mono (D:=D) (a:=a) j),
      congrArg (fun k => k*t*ovr D (A∪Q) a) e,Nat.zero_le (t*ovr D (A∪Q) a)]
  linarith only [margin,loss,y,Nat.mul_le_mul_left (t-2) x,congrArg (fun k => k*(t+1)*n*A.card) e]

lemma donorWin {n a t : ℕ} {S D : Finset (Fin n)}
    {F A Q : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : A∪Q ⊆ F) (s : thin D (A∪Q)) (dis : Disjoint A Q)
    (paid : A.card*n ≤ (fv D A).card*a)
    (guard : ∀ G ∈ F, active D a t G → Disjoint G (D ∩ zone A) →
      (∀ i ∈ G, (A.filter fun H => i ∈ H).card ≤ 1) →
      (G \ D).card*a ≤ n+(G ∩ fv D A).card*a)
    (margin : 1000*(A.card*n+t*t*ovr D (A ∪ Q) a)+20*A.card*n ≤ 1000*(Q.card*n))
    (count : (A∪Q).card ≤ 43*A.card)
    (either : Q.card*n ≤ (fv D Q).card*a ∨ (A∪Q).card*n ≤ (fv D (A∪Q)).card*a) :
    success S D F A a t := by
  have witness : ∃ (z : ℕ) (P : Finset (Finset (Fin n))),
      ((z=0 ∧ P=Q) ∨ (z=1 ∧ P=A∪Q)) ∧ P ⊆ F ∧ afford S D a P := by
    rcases either with y|y
    · have f' : Q ⊆ F := subset_union_right.trans f
      exact ⟨0,Q,.inl ⟨rfl,rfl⟩,f',(cost (covered h f')).mpr y⟩
    exact ⟨1,A∪Q,.inr ⟨rfl,rfl⟩,f,(cost (covered h f)).mpr y⟩
  obtain ⟨z,P,mode,pf,af⟩ := witness
  have sub := covered h f
  have sa : zone A ⊆ S := (bigger subset_union_left).trans sub
  have sf : fv D A ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans sa
  let M := order A Q t z
  have mb (G : Finset (Fin n)) : G ∈ M ↔ G ∈ A∪Q := by
    simp only [M,order,List.mem_append,EJRThree.mem,Finset.mem_toList,mem_union]
    simp [show 0<t+z by omega]
  have pq : P ⊆ A ∪ Q := by
    rcases mode with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact subset_union_right
    exact fun _ g => g
  have paidP := (cost (covered h pf)).mp af
  refine ⟨P,A∪Q,f,count,1,M,EJRBatch.bill D A t 1 1,fun i => t*amt D A Q t z i,by decide,pq,f,paidP,
    fun G g => (mb G).mp g,fun G g => (mb G).mpr (pq g),?_,?_,?_,?_,?_⟩
  · intro i si
    simpa only [mul_one,M] using settle (D:=D) ht mode si
  · intro i _ out
    have outside : i ∉ zone A := fun e => out (bigger (show A ⊆ A∪Q from subset_union_left) e)
    simp [EJRBatch.bill,amt,jr,zone_eq,out,outside]
  · intro i _
    exact Nat.le_add_right _ _
  · have len : M.length=(t+z)*A.card+Q.card := by simp [M,order,long]
    rw [len,← mul_sum]
    simp only [amt,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,
      sumJ ds,sumJ sub,sumJ sa,sumJ sf]
    linarith only [poolWin ht h f s dis margin,Nat.mul_le_mul_left (t*z) paid]
  intro G g unsat
  by_contra! cheap
  have d : Disjoint G (D ∩ zone A) := by
    apply disjoint_left.mpr
    intro i x both
    have y := occ.mp (mem_inter.mp both).2
    have u := unsat i x
    unfold M order at u
    rw [initial,bonus,if_pos (mem_inter.mp both).1,plus,often] at u
    have := Nat.mul_le_mul_left (t+z) y
    omega
  obtain ⟨ac,bad⟩ := miss ht (h G g).2 (L:=1) (q:=1) (B:=A) (D:=D) (by simpa using cheap)
  simp only [one_mul] at bad
  have m : ∀ i ∈ G, (A.filter fun H => i ∈ H).card ≤ 1 := by
    intro i x
    rw [← degFilter]
    have u := unsat i x
    unfold M order at u
    rw [initial,plus,often] at u
    by_contra! v
    have := Nat.mul_le_mul_left (t+z) v
    omega
  have := guard G g ac d m
  omega

structure Problem (S D : Finset (Fin n)) (F A : Finset (Finset (Fin n))) (a t X : ℕ) : Prop where
  ht : 4≤t
  ds : D ⊆ S
  h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)
  fail : ¬ success S D F A a t
  start : peak D F A a t X
  pos : 0<X
  count : 0<A.card
  seeds : ∀ G ∈ F, active D a t G → (D ∩ G).Nonempty
  cap : ∀ B, eligible D F B a t → B.card ≤ 42*A.card →
    32*ovr D B a ≤ 33*44*surplus D B a →
      30000000*t*t*surplus D B a ≤ 185*A.card*n

lemma sizeWin (r : Run D F A B a t b p) : (A∪B).card ≤ 43*A.card := by
  rw [card_union_of_disjoint r.dis]
  have := r.len.trans (Nat.mul_le_mul_right A.card r.small)
  omega

lemma limitsWin (u : Problem S D F A a t X) (r : Run D F A B a t b p) :
    30000000*t*surplus D (A∪B) a ≤ 370*A.card*n ∧
    30000000*t*t*ovr D (A∪B) a ≤ 8600*A.card*n := by
  have e := elsx u.ht u.h u.start.1
  have f := u.start.2.1
  have small : ovr D A a ≤ surplus D A a := by omega
  have l := u.cap A u.start.1 (by omega) (by omega)
  have h := r.small
  have m := u.cap B (narrow r.el subset_union_right)
    (r.len.trans (Nat.mul_le_mul_right A.card h)) r.cap
  constructor
  · have eq : surplus D (A∪B) a = surplus D A a + surplus D B a := sum_union r.dis
    rw [eq]
    have ht := u.ht
    have y := Nat.mul_le_mul_right (surplus D A a+surplus D B a)
      (Nat.mul_le_mul_left t (show 1≤t by omega))
    linarith only [l,m,y]
  have y := Nat.mul_le_mul_right (surplus D B a) (show 33*(b+2) ≤ 33*44 by omega)
  have z : 32*ovr D (A∪B) a ≤ 32*surplus D A a + 33*44*surplus D B a := by
    have := r.cost
    omega
  linarith only [l,m,Nat.mul_le_mul_left (30000000*t*t) z,Nat.zero_le (A.card*n)]

lemma budgetWin (r : Run D F A B a t b p) (u : Problem S D F A a t X) :
    1000*(32*(A.card+(A∪B).card)*n+t*(33*(b+2))*surplus D (A∪B) a+
      t*t*(33*(b+2))*ovr D (A∪B) a)+(33*(b+2))*(20*A.card)*n ≤
      1000*((33*(b+2))*A.card*n) := by
  rw [card_union_of_disjoint r.dis]
  obtain ⟨l,m⟩ := limitsWin u r
  linarith only [Nat.mul_le_mul_left (b+2) l,Nat.mul_le_mul_left (b+2) m,
    Nat.mul_le_mul_right n r.len,Nat.zero_le ((b+2)*A.card*n)]

lemma extraWin (r : Run D F A B a t b p) (u : Problem S D F A a t X) {Q : Finset (Finset (Fin n))}
    (sub : Q ⊆ B) (big : 33*A.card ≤ 32*Q.card) :
    surplus D Q a < ovr D Q a ∧ X + ovr D A a < ovr D (A ∪ B) a := by
  have v : A ∪ Q ⊆ A ∪ B := union_subset_union_right sub
  have e := narrow r.el v
  have m := (limitsWin u r).2
  have money : 1000*(A.card*n+t*t*ovr D (A ∪ Q) a)+20*A.card*n ≤ 1000*(Q.card*n) := by
    linarith only [Nat.mul_le_mul_right n big,m,Nat.mul_le_mul_left (t*t) (ov_mono (a:=a) (D:=D) v),
      Nat.zero_le (A.card*n)]
  have paid := u.start.2.1
  have no := fun h => u.fail (donorWin u.ht u.ds u.h
    (fun G g => (e.1 G g).1) e.2.1 (Disjoint.mono_right sub r.dis)
    (show A.card*n ≤ (fv D A).card*a by omega)
    (fun _ => ins u.ht u.h u.start) money ((card_le_card v).trans (sizeWin r)) h)
  have ban := not_or.mp no
  have vq := elsx u.ht u.h (narrow r.el (sub.trans subset_union_right))
  have va := elsx u.ht u.h u.start.1
  have vz := elsx u.ht u.h e
  have le := ov_mono (D:=D) (a:=a) v
  have lt : surplus D A a ≤ surplus D (A∪Q) a :=
    sum_le_sum_of_subset subset_union_left
  omega

lemma growWin (r : Run D F A B a t b p) (u : Problem S D F A a t X)
    (room : B.card < b*A.card) :
    ∃ Q, Q.card=B.card+1 ∧ Run D F A Q a t b p := by
  have paid := u.start.2.1
  have el := r.el
  obtain ⟨G,g,v,d,l,z⟩ := ledgerWin u.ht u.ds u.h
    (show 0<33*(b+2) by omega) (show 32≤33*(b+2) by omega)
    (show A ⊆ A∪B from subset_union_left) (fun H j => (el.1 H j).1) el.2.1
    (show A.card*n ≤ (fv D A).card*a by omega)
    (fun H j => large u.ht (u.h H (el.1 H j).1).2 (el.1 H j).2) (budgetWin r u) (sizeWin r) u.fail
  have fresh : G ∉ A ∪ B := by
    intro j
    obtain ⟨i,e⟩ := u.seeds G g v
    obtain ⟨y,x⟩ := mem_inter.mp e
    exact disjoint_left.mp d x (mem_inter.mpr ⟨y,EJRBatch.trim j x⟩)
  have no : G ∉ B := fun j => fresh (mem_union_right _ j)
  have eq : A ∪ insert G B = insert G (A∪B) := by ext; simp
  have len := card_insert_of_notMem no
  refine ⟨insert G B,len,?_,?_,?_,r.small,?_⟩
  · rw [eq]
    refine ⟨?_,addthin el.2.1 d,joinTwice el.2.2 l⟩
    intro J j
    rcases mem_insert.mp j with rfl|j
    · exact ⟨g,v⟩
    exact el.1 J j
  · apply disjoint_left.mpr
    intro H j y
    rcases mem_insert.mp y with rfl|k
    · exact fresh (mem_union_left _ j)
    exact disjoint_left.mp r.dis j k
  · omega
  rw [eq,ov_add fresh,show surplus D (insert G B) a = (G \ D).card*a-n+surplus D B a
      by rw [surplus,sum_insert no];rfl]
  linarith only [z,r.cost]

lemma extendWin {n a t X b p : ℕ} {S D : Finset (Fin n)}
    {F A B : Finset (Finset (Fin n))} (u : Problem S D F A a t X)
    (r : Run D F A B a t b p) (len : B.card=b*A.card) (next : b+1≤42) :
    ∃ Q, Q.card=(b+1)*A.card ∧ Run D F A Q a t (b+1) (p+surplus D B a) := by
  have go (j : ℕ) (l : j ≤ A.card) :
      ∃ Q, Q.card=b*A.card+j ∧ Run D F A Q a t (b+1) (p+surplus D B a) := by
    induction j with
    | zero =>
      refine ⟨B,by omega,r.el,r.dis,?_,next,?_⟩
      · rw [add_mul,one_mul]
        omega
      linarith only [r.cost]
    | succ j ih =>
      obtain ⟨Q,e,v⟩ := ih (by omega)
      obtain ⟨J,o,w⟩ := growWin v u (by rw [add_mul,one_mul];omega)
      exact ⟨J,by omega,w⟩
  simpa [add_mul] using go A.card le_rfl

private lemma combineWin {j k r b W S p : ℕ} (h : 0<r) (e : j=b*r)
    (cost : 32*W+33*p ≤ 33*(b+2)*S)
    (low : (j-1)*S ≤ (k-1)*W) (size : 32*(k-1) ≤ 33*r) :
    1089*p ≤ (65*b+3202)*S := by
  have z : 32*b*S ≤ 32*S+33*W := by
    apply Nat.le_of_mul_le_mul_left _ h
    have u : b*r ≤ (j-1)+r := by omega
    linarith only [Nat.mul_le_mul_right S u,Nat.mul_le_mul_right W size,low]
  linarith only [cost,z]

lemma prefixWin {n a t X b p : ℕ} {S D : Finset (Fin n)}
    {F A B : Finset (Finset (Fin n))} (u : Problem S D F A a t X)
    (r : Run D F A B a t b p) (len : B.card=b*A.card) (after : 2≤b) :
    32*X ≤ 33*(b+2)*surplus D B a ∧
    1089*p ≤ (65*b+3202)*surplus D B a := by
  let k := A.card + (A.card+31)/32
  have pos := u.count
  have fit : 2*A.card ≤ B.card := by rw [len]; exact Nat.mul_le_mul_right A.card after
  have kn : 0<k := by unfold k;omega
  have le : k ≤ B.card := by unfold k;omega
  have big : 33*A.card ≤ 32*k := by unfold k;omega
  obtain ⟨Q,sub,m,compare⟩ := ejr_batch_sample (a:=a) (narrow r.el subset_union_right).2.2 kn le
  obtain ⟨poor,debt⟩ := extraWin r u sub (by rwa [m])
  constructor
  · have := r.cost
    omega
  have l : (B.card-1)*surplus D B a ≤ (k-1)*ovr D B a := by
    apply Nat.le_of_mul_le_mul_left _ kn
    linarith only [compare,Nat.mul_le_mul_left (B.card*(B.card-1)) poor.le]
  exact combineWin pos len r.simple l (by unfold k;omega)

lemma noRunWin {X : ℕ} (u : Problem S D F A a t X) : False := by
  have many (b : ℕ) (l : b ≤ 42) :
      ∃ (B : Finset (Finset (Fin n))) (p : ℕ), B.card=b*A.card ∧ Run D F A B a t b p ∧
        lb b*X ≤ 10000*(p+surplus D B a) := by
    induction b with
    | zero =>
      refine ⟨∅,0,by simp,?_,by simp [lb_zero]⟩
      exact ⟨by simpa using u.start.1,by simp,by simp,l,by simp [surplus]⟩
    | succ b ih =>
      obtain ⟨B,p,len,r,rate⟩ := ih (by omega)
      obtain ⟨Q,e,v⟩ := extendWin u r len l
      refine ⟨Q,_,e,v,growth rate ?_ (fun y => (prefixWin u v e y).2)⟩
      intro eq
      have z := (prefixWin u v e (by omega)).1
      rw [eq] at z
      exact z
  obtain ⟨B,p,len,r,rate⟩ := many 42 le_rfl
  have le := ejr_batch_ceiling (narrow r.el subset_union_right).2.2 r.cap
    (fun Q sub => u.start.2.2 _ (narrow r.el (sub.trans subset_union_right)))
  exact ejr_batch_growth u.pos rate (prefixWin u r len (by decide)).2 le

end BigOffer

lemma residualBig {X : ℕ} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (jf : J ⊆ F)
    (ac : ∀ G ∈ J, active D a t G)
    (sm : ∀ G ∈ J, 10000000000*t*t*((G \ D).card*a-n) ≤ n) (r : ℕ)
    (pk : peak D J A a t X) (pos : 0<X) (big : r < 4*A.card) :
    ∃ (P Q : Finset (Finset (Fin n))), Q ⊆ J ∧ Q.card ≤ 43*A.card ∧
      offer S D F J P Q a t (20*A.card) 0 := by
  have hJ : ∀ G ∈ J, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a) := fun G g => h G (jf g)
  have count : 0<A.card := by omega
  have seeds (G : Finset (Fin n)) (g : G ∈ J) (_ : active D a t G) :
      (D ∩ G).Nonempty := by
    have z := sm G g
    have largeG := large ht (hJ G g).2 (ac G g)
    by_contra! no
    have e : G \ D = G := sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (by
      rw [inter_comm];exact no))
    rw [e] at z largeG
    have v : n ≤ t*(G.card*a-n) := by
      have p : G.card*a ≤ (G.card*a-n)+n := by omega
      linarith only [(hJ G g).2,Nat.mul_le_mul_left t p]
    linarith only [v,z,hn,Nat.mul_le_mul_right (t*(G.card*a-n)) ht]
  have good : BigOffer.success S D J A a t := by
    by_contra fail
    refine BigOffer.noRunWin (A:=A) (X:=X) (S:=S) (D:=D) (F:=J) (a:=a) (t:=t)
      ⟨ht,ds,hJ,fail,pk,pos,count,seeds,?_⟩
    intro B el l _
    have v := sum_le_sum (s:=B) (fun G g => sm G (el.1 G g).1)
    rw [← mul_sum,sum_const,smul_eq_mul] at v
    unfold surplus
    linarith only [v,Nat.mul_le_mul_right n l,Nat.zero_le (A.card*n)]
  obtain ⟨P,Q,qj,size,L,M,c,w,lp,pq,qsub,paid,ins,all,cash,off,low,budget,guard⟩ := good
  exact ⟨P,Q,qj,size,L,M,c,w,lp,pq,qsub.trans jf,paid,ins,all,cash,off,low,budget,guard⟩

end EJRAverage

namespace EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 2000000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B R I J P Q : Finset (Finset (Fin n))}

lemma choosePeak (ht : 4≤t) (h : ∀ G ∈ J, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (_ac : ∀ G ∈ J, active D a t G) :
    ∃ A X, peak D J A a t X ∧ (0<A.card → 0<X) := by
  classical
  let C := J.powerset.filter (fun B => eligible D J B a t)
  have eq (B : Finset (Finset (Fin n))) : B ∈ C ↔ eligible D J B a t := by
    simp only [C,mem_filter,mem_powerset]
    exact ⟨And.right,fun e => ⟨fun H j => (e.1 H j).1,e⟩⟩
  have em : eligible D J ∅ a t := by simp [eligible,thin,twice]
  let score := fun B => (fv D B).card*a-B.card*n
  obtain ⟨A,j,top⟩ := exists_max_image C score ⟨∅,(eq _).mpr em⟩
  have ul : ∀ Q, eligible D J Q a t → surplus D Q a ≤ ovr D Q a + score A := by
    intro Q el
    have le := top Q ((eq Q).mpr el)
    have e := elsx ht h el
    dsimp only [score] at le ⊢
    omega
  by_cases z : 0<score A
  · refine ⟨A,score A,⟨(eq A).mp j,?_,ul⟩,fun _ => z⟩
    unfold score at z ⊢
    omega
  have y : score A=0 := by omega
  rw [y] at ul
  exact ⟨∅,0,⟨em,by simp [fv],ul⟩,by simp⟩

lemma residualSmall {X : ℕ} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (jf : J ⊆ F)
    (sm : ∀ G ∈ J, 10000000000*t*t*((G \ D).card*a-n) ≤ n)
    (pk : peak D J A a t X) :
    offer S D F J ∅ A a t 0 (2000*A.card) := by
  have aj : A ⊆ J := fun G g => (pk.1.1 G g).1
  have af := aj.trans jf
  have hj := fun G (g : G ∈ J) => h G (jf g)
  have sa := covered h af
  have v : t*t*ovr D A a ≤ A.card*n := by
    have z := sum_le_sum (s:=A) (fun G g => sm G (aj g))
    rw [← mul_sum,sum_const,smul_eq_mul] at z
    have m := pk.2.1
    have d := elsx ht hj pk.1
    have y : ovr D A a ≤ surplus D A a := by omega
    unfold surplus at y
    linarith only [z,Nat.mul_le_mul_left (t*t) y,Nat.zero_le (t*t*ovr D A a)]
  have tg := ejr_batch_union h af pk.1.2.1
  have room : t*(t*A.card)*n ≤ t*((t-1)*(zone A).card)*a+2*A.card*n := by
    have b : t-1+1=t := by omega
    linarith only [Nat.mul_le_mul_left (t-1) tg,
      congrArg (fun k => k*(t+1)*n*A.card) b,
      congrArg (fun k => k*t*ovr D A a) b, v,Nat.zero_le (t*ovr D A a)]
  let M := order A ∅ t 0
  have modes : (0=0 ∧ (∅ : Finset (Finset (Fin n)))=∅) ∨
      (0=1 ∧ (∅ : Finset (Finset (Fin n)))=A∪∅) := .inl ⟨rfl,rfl⟩
  refine ⟨1,M,EJRBatch.bill D A t 1 1,fun i => t*amt D A ∅ t 0 i,by decide,
    empty_subset _,af,by simp,?_,by simp,?_,?_,?_,?_,?_⟩
  · intro G g
    simpa [M,order,EJRThree.mem,show 0<t by omega] using g
  · intro i si
    simpa only [mul_one,M] using (settle (A:=A) (Q:=∅) (D:=D) ht modes si)
  · intro i si out
    have y : i ∉ fv D A := by rw [zone_eq]; exact fun e => out (mem_sdiff.mp e).1
    simp [amt,EJRBatch.bill,jr,out,y]
  · intro i si
    exact Nat.le_add_right _ _
  · have len : M.length=t*A.card := by simp [M,order,long]
    have e : t-2+1=t-1 := by omega
    rw [len,← mul_sum]
    simp only [amt,union_empty,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_const,
      smul_eq_mul,mul_one,sumJ ds,sumJ sa]
    linarith only [room,congrArg (fun k => t*k*(zone A).card*a) e]
  intro G g unsat
  by_contra! cheap
  have d : Disjoint G (D ∩ zone A) := by
    apply disjoint_left.mpr
    intro i x both
    have y := occ.mp (mem_inter.mp both).2
    have u := unsat i x
    unfold M order at u
    rw [initial,bonus,if_pos (mem_inter.mp both).1,plus,often] at u
    have := Nat.mul_le_mul_left (t+0) y
    omega
  obtain ⟨ac,bad⟩ := miss ht (hj G g).2 (L:=1) (q:=1) (B:=A) (D:=D) cheap
  simp only [one_mul] at bad
  have m : ∀ i ∈ G, (A.filter fun H => i ∈ H).card ≤ 1 := by
    intro i x
    rw [← degFilter]
    have u := unsat i x
    unfold M order at u
    rw [initial,plus,often] at u
    by_contra! overHit
    have := Nat.mul_le_mul_left (t+0) overHit
    omega
  have := ins ht hj pk g ac d m
  omega
end EJRAverage
open Finset EJRBatch EJRPrepaid EJRStrip EJRThree EJRAverage
open scoped Classical
set_option maxHeartbeats 2000000

theorem ejr_batch_paid_alternative {n a t : ℕ} {S D : Finset (Fin n)} {F J : Finset (Finset (Fin n))}
    (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (jf : J ⊆ F)
    (ac : ∀ G ∈ J, active D a t G)
    (sm : ∀ G ∈ J, 10000000000*t*t*((G \ D).card*a-n) ≤ n) (r : ℕ) :
    ∃ (P Q : Finset (Finset (Fin n))) (j : ℕ), Q ⊆ J ∧ Q.card ≤ 43*j ∧
     ((r < 4*j ∧ offer S D F J P Q a t (20*j) 0) ∨
      (4*j ≤ r ∧ P=∅ ∧ offer S D F J P Q a t 0 (2000*j))) := by
  obtain ⟨A,X,pk,pos⟩ := choosePeak ht (fun G g => h G (jf g)) ac
  by_cases z : r < 4*A.card
  · obtain ⟨P,Q,f,v,o⟩ := residualBig hn ht ds h jf ac sm r pk (pos (by omega)) z
    exact ⟨P,Q,A.card,f,v,.inl ⟨z,o⟩⟩
  exact ⟨∅,A,A.card,fun G g => (pk.1.1 G g).1,by omega,
    .inr ⟨by omega,rfl,residualSmall ht ds h jf sm pk⟩⟩
