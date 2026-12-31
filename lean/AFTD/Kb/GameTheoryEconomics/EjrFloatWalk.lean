import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatPressure
import AFTD.Kb.GameTheoryEconomics.EjrFloatFinish
import AFTD.Kb.GameTheoryEconomics.EjrFloatShift
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrFloatBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_float_walk

Topic: social_choice   Node: fdef87c9be26

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Induct on remaining seed slots. First adjust the shift to fund the prices. If the fee test fails, pay for one more purchase, charging the bank and the raw expenditure to the same decrease in slots.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let h count purchases with two additional hits on seeds. Write U for ordinary fresh voters, outside the seeds and promoted demands. Slots count unused hits up to t+1 on seeds. For a natural function f and shift d define the rise at h>0 as f(d+h) and the energy as the sum of f at indices below d+h. Both are zero at zero hits. The bank is total energy on ordinary fresh voters. Write face for total baseline balances at scale t before clipping. A wallet of X means V times face covers Vt times required expenditure, 3aX and a times the number of slots. Suppose the list contains its affordable promotions, the hit counts satisfy the local bounds and there is a wallet of X. On each active, unwitnessed demand assume seed mass at least Vn/((V+1)t), V≥4. Assume 3t≤4b and f obeys the growth, cap and initialization conditions of ejr_float_dyadic. For d≤b assume 8Vt times the bank plus 12QX(b−d) plus 9tQ times remaining slots is at most 9tQX. Then the given promotions admit a prepaid scheme.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I V : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

def stable (S D U : Finset (Fin n)) (M : Blocks n) (f : ℕ → ℕ)
    (b d t Q V X : ℕ) :=
  2*(4*V*t)*bank S U f d (initial D M)+(b-d)*(12*Q*X)+
    9*t*Q*slots S D t (initial D M) ≤ 9*t*Q*X

lemma adapt {X : ℕ} (htime : 3*t≤4*b) (db : d≤b)
    (slow : ∀ j, f (j+1) ≤ 2*f j)
    (st : stable S D U M f b d t Q V X) :
    ∃ j≤b, V*t*(∑ i ∈ S, boost U f j (initial D M) i) ≤ 3*Q*X ∧
      stable S D U M f b j t Q V X := by
  unfold stable at st ⊢
  obtain ⟨j,lj,c,s⟩ := ejr_float_shift S U f slow (initial D M) (4*V*t) (12*Q*X) db
    (by linarith only [st,Nat.mul_le_mul_right (Q*X) htime,
      Nat.zero_le (t*Q*slots S D t (initial D M))])
  exact ⟨j,lj.trans db,by linarith only [c],by linarith only [st,s]⟩

lemma transfer {X : ℕ} (w : wallet S D U M a t V X) (s : stable S D U M f b d t Q V X)
    (slot : slots S D t (initial D (G::M)) + (G ∩ D).card = slots S D t (initial D M))
    (step : V*t*n + V*face S D U t (initial D M)*a ≤
      V*face S D U t (initial D (G::M))*a + (G ∩ D).card*a)
    (cost : 8*V*bank S U f d (initial D (G::M)) ≤ 8*V*bank S U f d (initial D M) +
      9*Q*(G ∩ D).card) :
    wallet S D U (G::M) a t V X ∧ stable S D U (G::M) f b d t Q V X := by
  unfold wallet at w ⊢
  unfold stable at s ⊢
  constructor
  · rw [List.length_cons]
    linarith only [w,step,congrArg (· * a) slot]
  linarith only [s,Nat.mul_le_mul_left t cost,congrArg (fun k => t*Q*k) slot]

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_walk {n a t b d Q I V X : ℕ} {S D : Finset (Fin n)}
    {M : Blocks n} {F P : Finset (Finset (Fin n))} {f : ℕ → ℕ}
    (ht : 4≤t) (q : 0<Q) (big : 4≤V) (pf : P ⊆ F) (af : afford S D a P)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (htime : 3*t≤4*b) (price : ∀ j, f j ≤ Q) (hi : ∀ j, t≤j → f j=Q)
    (slow : ∀ j, f (j+1) ≤ 2*f j) (first : ∑ j ∈ range (b+1), f j ≤ I)
    (tiny : 16*t*V*I ≤ Q) (db : d≤b) (ins : inside F M) (incP : ∀ G ∈ P, G ∈ M)
    (cap : reach S D (rest S D P) M t)
    (target : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) →
      EJRBatch.active D a t G → V*n ≤ (V+1)*t*(G ∩ D).card*a)
    (cash : wallet S D (rest S D P) M a t V X)
    (st : stable S D (rest S D P) M f b d t Q V X) :
    ∃ L c r, scheme S D F P a t (Q*t) L c r := by
  let U := rest S D P
  suffices run : ∀ k, slots S D t (initial D M) ≤ k →
      ∃ L c r, scheme S D F P a t (Q*t) L c r from run _ le_rfl
  intro k
  induction k using Nat.strong_induction_on generalizing M d with
  | h k ih =>
    intro bound
    obtain ⟨j,jb,sp,s⟩ := adapt htime db slow st
    by_cases fees : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → Q*t*n ≤
        (∑ i ∈ G, fare Q t (jr D i) (boost U f j (initial D M) i))*a
    · exact ⟨M,ejr_float_finish ht q big pf af ins incP cap price hi cash sp fees⟩
    push Not at fees
    obtain ⟨G,g,low,cheap⟩ := fees
    obtain ⟨p,v,w⟩ := ejr_float_pressure ht q big jb first tiny
      (h G g).1 (h G g).2 (target G g low) low cheap
    have e := (ejr_float_move (U:=U) ht (h G g).1 low).1
    have lt : slots S D t (initial D (G::M)) < k := by omega
    obtain ⟨u,y⟩ := transfer cash s e v w
    refine ih _ lt jb ?_ ?_ (reach_inc cap low) ?_ u y le_rfl
    · intro H hm
      exact (List.mem_cons.mp hm).elim (fun e => e.symm ▸ g) (ins H)
    · exact fun H hv => List.mem_cons_of_mem _ (incP H hv)
    intro H m l
    apply target H m
    intro i hi
    have z := l i hi
    rw [inc] at z
    omega
