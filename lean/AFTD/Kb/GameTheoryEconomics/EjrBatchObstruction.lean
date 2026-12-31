import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchPrefix
import AFTD.Kb.GameTheoryEconomics.EjrBatchGrowth
import AFTD.Kb.GameTheoryEconomics.EjrBatchCeiling
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrBatchExtend
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_obstruction

Topic: social_choice   Node: b8eacf8f074e

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Under either smallness hypothesis derive the cap by sampling or by summing. Grow 42 batches, carrying the sum of previous surpluses. The recurrence forces a final surplus above its sample bound.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. An eligible family consists of active demands with seed degree at most one and fresh degree at most two. Its slack is S(B)−W(B), the fresh union mass minus n times the demand count. Suppose every active demand contains a seed and no prepaid scheme exists. Every eligible A of maximum slack X satisfies 300000 t² X > |A| n. Also some active demand has fresh mass greater than n+n/(100000 t²).
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}


lemma noRun {X : ℕ} (u : Trouble S D F A a t X) : False := by
  have many (b : ℕ) (l : b ≤ 42) :
      ∃ (B : Finset (Finset (Fin n))) (p : ℕ), B.card=b*A.card ∧ Run D F A B a t b p ∧
        lb b*X ≤ 10000*(p+surplus D B a) := by
    induction b with
    | zero =>
      refine ⟨∅,0,by simp,?_,by simp [lb_zero]⟩
      exact ⟨by simpa using u.start.1,by simp,by simp,l,by simp [surplus]⟩
    | succ b ih =>
      obtain ⟨B,p,len,r,rate⟩ := ih (by omega)
      obtain ⟨Q,e,v⟩ := ejr_batch_extend u r len l
      refine ⟨Q,_,e,v,growth rate ?_ (fun y => (ejr_batch_prefix u v e y).2)⟩
      intro eq
      have z := (ejr_batch_prefix u v e (by omega)).1
      rw [eq] at z
      exact z
  obtain ⟨B,p,len,r,rate⟩ := many 42 le_rfl
  have le := ejr_batch_ceiling (narrow r.el subset_union_right).2.2 r.cap
    (fun Q sub => u.start.2.2 _ (narrow r.el (sub.trans subset_union_right)))
  exact ejr_batch_growth u.pos rate (ejr_batch_prefix u r len (by decide)).2 le
end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_obstruction {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (seeds : ∀ G ∈ F, active D a t G → (D ∩ G).Nonempty)
    (fail : ¬possible S D F a t) :
    (∀ A X, peak D F A a t X → A.card*n < 300000*t*t*X) ∧
    ∃ G ∈ F, active D a t G ∧ n < 100000*t*t*((G \ D).card*a-n) := by
  obtain ⟨J,Y,c,y,r⟩ := ejr_batch_peak ht ds h fail
  constructor
  · intro A X p
    by_contra! high
    have pos : 0<X := by
      have z := p.2.2 _ r.1
      have e := elsx ht h r.1
      have v := r.2.1
      omega
    have count : 0<A.card := by
      by_contra! z
      have e := p.2.1
      rw [card_eq_zero.mp (by omega : A.card=0)] at e
      simp [fv] at e
      omega
    refine noRun (A:=A) (X:=X) (S:=S) (D:=D) (F:=F) (a:=a) (t:=t)
      ⟨ht,ds,h,fail,p,pos,count,seeds,?_⟩
    intro B el _ cap
    have v := ejr_batch_ceiling el.2.2 cap (fun _ sub => p.2.2 _ (narrow el sub))
    linarith only [high,Nat.mul_le_mul_left (300000*t*t) v]
  by_contra! all
  refine noRun (A:=J) (X:=Y) (S:=S) (D:=D) (F:=F) (a:=a) (t:=t)
    ⟨ht,ds,h,fail,r,y,c,seeds,?_⟩
  intro B el l _
  have v := sum_le_sum (s:=B) (fun G g => all G (el.1 G g).1 (el.1 G g).2)
  rw [← mul_sum,sum_const,smul_eq_mul] at v
  unfold surplus
  linarith only [v,Nat.mul_le_mul_right n l,Nat.zero_le (J.card*n)]
