import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchDonors
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_extend

Topic: social_choice   Node: 1f3ff7995b2b

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Use q=32 and L=33(b+3) in the ledger. The cap pays for every step. An uncovered demand that fails the fee test avoids all marked seeds and all double contacts. Its seed makes the demand new.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. An eligible family consists of active demands with seed degree at most one and fresh degree at most two. Its slack is S(B)−W(B), the fresh union mass minus n times the demand count. In a failure with seeds in every active demand take a family A of r members with maximum eligible slack X>0. Suppose 300000 t² S(H) ≤ 185 r n on eligible families of at most 42r members with 32 W(H) ≤ 33·44 S(H). Suppose B is disjoint from A with eligible union, br members for b<42, and 32 W(A∪B)+33p ≤ 32 W(A)+33(b+2) S(B). Then such a family also exists at b+1 with parameter p+S(B).
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}


variable {X p b : ℕ}

lemma ov_union (D : Finset (Fin n)) (a : ℕ) (ab : Disjoint A B) :
    ovr D A a + ovr D B a ≤ ovr D (A ∪ B) a := by
  have v := ov_id D (A ∪ B) a
  rw [sum_union ab,← ov_id,← ov_id] at v
  have e : fv D (A∪B) = fv D A ∪ fv D B := by simp [fv,union_biUnion]
  rw [e] at v
  have l := Nat.mul_le_mul_right a (card_union_le (fv D A) (fv D B))
  rw [add_mul] at l
  omega

structure Trouble (S D : Finset (Fin n)) (F A : Finset (Finset (Fin n))) (a t X : ℕ) : Prop where
  ht : 4≤t
  ds : D ⊆ S
  h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)
  fail : ¬possible S D F a t
  start : peak D F A a t X
  pos : 0<X
  count : 0<A.card
  seeds : ∀ G ∈ F, active D a t G → (D ∩ G).Nonempty
  cap : ∀ B, eligible D F B a t → B.card ≤ 42*A.card →
    32*ovr D B a ≤ 33*44*surplus D B a →
      300000*t*t*surplus D B a ≤ 185*A.card*n

structure Run (D : Finset (Fin n)) (F A B : Finset (Finset (Fin n))) (a t b p : ℕ) : Prop where
  el : eligible D F (A∪B) a t
  dis : Disjoint A B
  len : B.card ≤ b*A.card
  small : b ≤ 42
  cost : 32*ovr D (A∪B) a+33*p ≤ 32*ovr D A a + 33*(b+2)*surplus D B a

lemma Run.simple (r : Run D F A B a t b p) :
    32*ovr D B a+33*p ≤ 33*(b+2)*surplus D B a := by
  have := ov_union D a r.dis
  have := r.cost
  omega

lemma Run.cap (r : Run D F A B a t b p) :
    32*ovr D B a ≤ 33*44*surplus D B a := by
  have upper := r.small
  have y := Nat.mul_le_mul_right (surplus D B a) (show 33*(b+2) ≤ 33*44 by omega)
  have := r.simple
  omega

lemma limits (u : Trouble S D F A a t X) (r : Run D F A B a t b p) :
    300000*t*surplus D (A∪B) a ≤ 370*A.card*n ∧
    300000*t*t*ovr D (A∪B) a ≤ 8600*A.card*n := by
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
  linarith only [l,m,Nat.mul_le_mul_left (300000*t*t) z,Nat.zero_le (A.card*n)]

lemma Run.budget (r : Run D F A B a t b p) (u : Trouble S D F A a t X) :
    32*(A.card+(A∪B).card)*n+t*(33*(b+2))*surplus D (A∪B) a+
      t*t*(33*(b+2))*ovr D (A∪B) a ≤ (33*(b+2))*A.card*n := by
  rw [card_union_of_disjoint r.dis]
  obtain ⟨l,m⟩ := limits u r
  linarith only [Nat.mul_le_mul_left (b+2) l,Nat.mul_le_mul_left (b+2) m,
    Nat.mul_le_mul_right n r.len,Nat.zero_le ((b+2)*A.card*n)]

lemma Run.extra (r : Run D F A B a t b p) (u : Trouble S D F A a t X) {Q : Finset (Finset (Fin n))}
    (sub : Q ⊆ B) (big : 33*A.card ≤ 32*Q.card) :
    surplus D Q a < ovr D Q a ∧ X + ovr D A a < ovr D (A ∪ B) a := by
  have v : A ∪ Q ⊆ A ∪ B := union_subset_union_right sub
  have e := narrow r.el v
  have m := (limits u r).2
  have money : A.card*n + t*t*ovr D (A ∪ Q) a ≤ Q.card*n := by
    linarith only [Nat.mul_le_mul_right n big,m,Nat.mul_le_mul_left (t*t) (ov_mono (a:=a) (D:=D) v),
      Nat.zero_le (A.card*n)]
  have paid := u.start.2.1
  have no := fun h => u.fail (ejr_batch_donors u.ht u.ds u.h
    (fun G g => (e.1 G g).1) e.2.1 (Disjoint.mono_right sub r.dis)
    (show A.card*n ≤ (fv D A).card*a by omega)
    (fun _ => ins u.ht u.h u.start) money h)
  have ban := not_or.mp no
  have vq := elsx u.ht u.h (narrow r.el (sub.trans subset_union_right))
  have va := elsx u.ht u.h u.start.1
  have vz := elsx u.ht u.h e
  have le := ov_mono (D:=D) (a:=a) v
  have lt : surplus D A a ≤ surplus D (A∪Q) a :=
    sum_le_sum_of_subset subset_union_left
  omega

lemma Run.grow (r : Run D F A B a t b p) (u : Trouble S D F A a t X)
    (room : B.card < b*A.card) :
    ∃ Q, Q.card=B.card+1 ∧ Run D F A Q a t b p := by
  have paid := u.start.2.1
  have el := r.el
  obtain ⟨G,g,v,d,l,z⟩ := ejr_batch_ledger u.ht u.ds u.h
    (show 0<33*(b+2) by omega) (show 32≤33*(b+2) by omega)
    (show A ⊆ A∪B from subset_union_left) (fun H j => (el.1 H j).1) el.2.1
    (show A.card*n ≤ (fv D A).card*a by omega)
    (fun H j => large u.ht (u.h H (el.1 H j).1).2 (el.1 H j).2) (r.budget u) u.fail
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
end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_extend {n a t X b p : ℕ} {S D : Finset (Fin n)}
    {F A B : Finset (Finset (Fin n))} (u : Trouble S D F A a t X)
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
      obtain ⟨J,o,w⟩ := v.grow u (by rw [add_mul,one_mul];omega)
      exact ⟨J,by omega,w⟩
  simpa [add_mul] using go A.card le_rfl
