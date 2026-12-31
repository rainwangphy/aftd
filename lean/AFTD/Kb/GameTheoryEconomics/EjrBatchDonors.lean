import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_donors

Topic: social_choice   Node: 229cd201a254

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Buy Q once promoted and A either t times unpromoted or t+1 times promoted. Give unit price to seeds and voters on A. Charge repeated fresh contacts once in the union calculation and use the promotion test to pay for a possible extra copy.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. Take disjoint subfamilies A,Q with combined seed degree at most one and A affordable. Assume every active demand avoiding the seeds and double contacts of A has fresh overlap with A at least its fresh excess. If (|Q|−|A|)n covers t² W(A∪Q), then affordability of Q or A∪Q suffices for a prepaid scheme.
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}


lemma joint (A Q : Finset (Finset (Fin n))) : zone (A ∪ Q) = zone A ∪ zone Q := by
  simp [zone,union_biUnion]

def amt (D : Finset (Fin n)) (A Q : Finset (Finset (Fin n))) (t z : ℕ) (i : Fin n) :=
  1+jr D i+(t-2)*jr (zone A) i+jr (zone (A ∪ Q)) i+z*jr (fv D A) i

noncomputable def order (A Q : Finset (Finset (Fin n))) (t z : ℕ) :=
  copies A.toList (t+z) ++ Q.toList

lemma jle (A : Finset (Finset (Fin n))) (i : Fin n) : jr (zone A) i ≤ deg A.toList i := by
  unfold jr
  split
  next g => exact occ.mp g
  exact Nat.zero_le _

lemma settle {z : ℕ} (ht : 4≤t) (modes : (z=0 ∧ P=Q) ∨ (z=1 ∧ P=A∪Q))
    {i : Fin n} (si : i ∈ S) :
    let h := initial D (order A Q t z) i
    let u := jr (rest S D P) i
    bill D A t 1 1 i ≤ t ∧ t*amt D A Q t z i ≤ t*(1+h) ∧
      t*amt D A Q t z i+bill D A t 1 1 i*(t+1-h-u)+t*u ≤ t*(1+t) := by
  let low := 2*jr D i+((t+z)*jr (zone A) i+jr (zone Q) i)
  have lower : low ≤ initial D (order A Q t z) i := by
    unfold initial low order
    rw [plus,often,show bonus D i=2*jr D i by by_cases d : i ∈ D <;> simp [bonus,jr,d]]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ (jle A i)) (jle Q i)) _
  let u := jr (rest S D P) i
  have e (B : Finset (Finset (Fin n))) : rest S D B = (S \ D) \ zone B := rfl
  suffices x : bill D A t 1 1 i ≤ t ∧ t*amt D A Q t z i ≤ t*(1+low) ∧
      t*amt D A Q t z i+bill D A t 1 1 i*(t+1-low-u)+t*u ≤ t*(1+t) from
    ⟨x.1,EJRStrip.local_mono x.1 x.2.1 x.2.2 lower le_rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rcases modes with ⟨rfl,eq⟩|⟨rfl,eq⟩ <;> subst P <;>
    by_cases d : i ∈ D <;> by_cases b : i ∈ zone A <;> by_cases c : i ∈ zone Q <;>
    simp [bill,amt,jr,low,u,e,zone_eq,joint,si,d,b,c,
      show 4+k-2=2+k by omega,show 4+k-1=3+k by omega,show 4+k+1-2=3+k by omega,
      show 4+k+1-(2+1)=2+k by omega,show 4+k+1-(2+(4+k))=0 by omega,
      show 4+k+1-(2+(4+k+1))=0 by omega,show 4+k+1-(2+(4+k+1+1))=0 by omega] <;>
    repeat' first | apply And.intro | omega | nlinarith

lemma pool (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : A∪Q ⊆ F) (s : thin D (A∪Q)) (dis : Disjoint A Q)
    (margin : A.card*n + t*t*ovr D (A ∪ Q) a ≤ Q.card*n) :
    (t*A.card+Q.card)*n ≤ ((t-2)*(zone A).card+(zone (A∪Q)).card)*a := by
  have y := ejr_batch_union h f s
  rw [card_union_of_disjoint dis] at y
  have j : A ⊆ A∪Q := subset_union_left
  have x := ejr_batch_union h (j.trans f) (tin s j)
  have e := Nat.sub_add_cancel (show 2 ≤ t by omega)
  have loss : (t-2)*t*ovr D A a+t*ovr D (A∪Q) a ≤ t*t*ovr D (A∪Q) a := by
    linarith only [Nat.mul_le_mul_left ((t-2)*t) (ov_mono (D:=D) (a:=a) j),
      congrArg (fun k => k*t*ovr D (A∪Q) a) e,Nat.zero_le (t*ovr D (A∪Q) a)]
  apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
  linarith only [margin,loss,y,Nat.mul_le_mul_left (t-2) x,congrArg (fun k => k*(t+1)*n*A.card) e]
end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_donors {n a t : ℕ} {S D : Finset (Fin n)}
    {F A Q : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : A∪Q ⊆ F) (s : thin D (A∪Q)) (dis : Disjoint A Q)
    (paid : A.card*n ≤ (fv D A).card*a)
    (guard : ∀ G ∈ F, active D a t G → Disjoint G (D ∩ zone A) →
      (∀ i ∈ G, (A.filter fun H => i ∈ H).card ≤ 1) →
      (G \ D).card*a ≤ n+(G ∩ fv D A).card*a)
    (margin : A.card*n + t*t*ovr D (A ∪ Q) a ≤ Q.card*n)
    (either : Q.card*n ≤ (fv D Q).card*a ∨ (A∪Q).card*n ≤ (fv D (A∪Q)).card*a) :
    possible S D F a t := by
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
  refine ⟨P,t,M,bill D A t 1 1,fun i => t*amt D A Q t z i,by omega,pf,af,
    fun G g => f ((mb G).mp g),?_,fun _ si => settle ht mode si,?_,?_⟩
  · intro G g
    apply (mb G).mpr
    rcases mode with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact mem_union_right _ g
    exact g
  · rw [← mul_sum,mul_assoc]
    apply Nat.mul_le_mul_left
    have len : M.length=(t+z)*A.card+Q.card := by simp [M,order,long]
    rw [len]
    simp only [amt,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,
      sumJ ds,sumJ sub,sumJ sa,sumJ sf]
    linarith only [pool ht h f s dis margin,Nat.mul_le_mul_left z paid]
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
