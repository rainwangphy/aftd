import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchExtend
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak

/-!
# ejr_batch_prefix

Topic: social_choice   Node: a851b9ea9519

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Test the two alternatives for buying a subfamily of size r+⌈r/32⌉. Failure of joint promotion forces large total overlap. Failure of separate promotion on every sample bounds the cumulative surplus.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. An eligible family consists of active demands with seed degree at most one and fresh degree at most two. Its slack is S(B)−W(B), the fresh union mass minus n times the demand count. Under the same failure and cap hypotheses as ejr_batch_extend, take a family B disjoint from A of size b times the size of A, with eligible union and 2≤b≤42. If 32 W(A∪B)+33p ≤ 32 W(A)+33(b+2) S(B), then 32 X ≤ 33(b+2) S(B) and 1089p ≤ (65b+3202) S(B).
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}


private lemma combine {j k r b W S p : ℕ} (h : 0<r) (e : j=b*r)
    (cost : 32*W+33*p ≤ 33*(b+2)*S)
    (low : (j-1)*S ≤ (k-1)*W) (size : 32*(k-1) ≤ 33*r) :
    1089*p ≤ (65*b+3202)*S := by
  have z : 32*b*S ≤ 32*S+33*W := by
    apply Nat.le_of_mul_le_mul_left _ h
    have u : b*r ≤ (j-1)+r := by omega
    linarith only [Nat.mul_le_mul_right S u,Nat.mul_le_mul_right W size,low]
  linarith only [cost,z]
end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_prefix {n a t X b p : ℕ} {S D : Finset (Fin n)}
    {F A B : Finset (Finset (Fin n))} (u : Trouble S D F A a t X)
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
  obtain ⟨poor,debt⟩ := r.extra u sub (by rwa [m])
  constructor
  · have := r.cost
    omega
  have l : (B.card-1)*surplus D B a ≤ (k-1)*ovr D B a := by
    apply Nat.le_of_mul_le_mul_left _ kn
    linarith only [compare,Nat.mul_le_mul_left (B.card*(B.card-1)) poor.le]
  exact EJRBatch.combine pos len r.simple l (by unfold k;omega)
