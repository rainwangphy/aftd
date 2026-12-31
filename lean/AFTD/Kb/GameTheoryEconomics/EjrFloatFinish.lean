import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove
import AFTD.Kb.GameTheoryEconomics.EjrFloatBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrFloatShift
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrFloatDyadic

/-!
# ejr_float_finish

Topic: social_choice   Node: 73291dc5a51a

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Sum the per-voter balance equalities and use the part of the budget set aside for price rises to cover both ordinary clipping and price costs.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let h count purchases with two additional hits on seeds. Write U for ordinary fresh voters, outside the seeds and promoted demands. Slots count unused hits up to t+1 on seeds. For a natural function f and shift d define the rise at h>0 as f(d+h) and the energy as the sum of f at indices below d+h. Both are zero at zero hits. The bank is total energy on ordinary fresh voters. Write face for total baseline balances at scale t before clipping. A wallet of X means V times face covers Vt times required expenditure, 3aX and a times the number of slots. Suppose the current demand list contains all affordable promotions, h≤t+1 and h plus the ordinary indicator is positive in S. Assume V≥4, Q>0, f≤Q and f equals Q from t on. With a wallet of X and Vt times total ordinary rise at most 3QX, if every unwitnessed demand pays at least n at baseline plus the ordinary rise divided by Qt, the list gives a prepaid scheme with these prices.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

def wallet (S D U : Finset (Fin n)) (M : Blocks n) (a t V X : ℕ) :=
  V*t*(M.length*n+(D.card+S.card)*a) + 3*X*a + slots S D t (initial D M)*a ≤
    V*face S D U t (initial D M)*a

def reach (S D U : Finset (Fin n)) (M : Blocks n) (t : ℕ) :=
  ∀ i ∈ S, initial D M i ≤ t+1 ∧ 1 ≤ initial D M i + jr U i

lemma reach_inc (h : reach S D U M t) (low : ∀ i ∈ G, initial D M i ≤ t) :
    reach S D U (G::M) t := by
  intro i si
  rw [inc]
  have := h i si
  by_cases m : i ∈ G
  · have z := low i m
    have e := scale G i
    omega
  simpa [jr,m] using this

lemma localPrice (ht : 4≤t) (cap : reach S D (rest S D P) M t)
    (price : ∀ j, f j ≤ Q) (hi : ∀ j, t≤j → f j=Q)
    (d : ℕ) (i : Fin n) (si : i ∈ S) :
    let h := initial D M i
    let U := rest S D P
    let u := jr U i
    let k := jr D i
    let z := boost U f d (initial D M) i
    fare Q t k z ≤ Q*t ∧ bal Q t k u h z ≤ Q*t*(1+h) ∧
    bal Q t k u h z + fare Q t k z*(t+1-h-u) + Q*t*u ≤ Q*t*(1+t) ∧
    bal Q t k u h z + t*z = Q*raw t k u h := by
  apply ejr_float_bound ht (cap i si).1 (small S D P i) (cap i si).2
  · have e : rise f d (initial D M i) ≤ Q := by unfold rise;split;omega;exact price _
    simpa [boost] using Nat.mul_le_mul (scale (rest S D P) i) e
  · intro e
    simp [boost,e]
  intro e w
  simp only [boost,e,one_mul,rise,if_neg (by omega : initial D M i ≠ 0)]
  apply hi
  omega

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_finish {n a t d Q V X : ℕ} {S D : Finset (Fin n)} {M : Blocks n}
    {F P : Finset (Finset (Fin n))} {f : ℕ → ℕ}
    (ht : 4≤t) (q : 0<Q) (big : 4≤V) (pf : P ⊆ F) (af : afford S D a P)
    (ins : inside F M) (incP : ∀ G ∈ P, G ∈ M)
    (cap : reach S D (rest S D P) M t)
    (price : ∀ j, f j ≤ Q) (hi : ∀ j, t≤j → f j=Q)
    (cash : wallet S D (rest S D P) M a t V X)
    (budget : V*t*(∑ i ∈ S, boost (rest S D P) f d (initial D M) i) ≤ 3*Q*X)
    (fees : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → Q*t*n ≤
      (∑ i ∈ G, fare Q t (jr D i) (boost (rest S D P) f d (initial D M) i))*a) :
    ∃ c r, scheme S D F P a t (Q*t) M c r := by
  let U := rest S D P
  let z := boost U f d (initial D M)
  let r i := bal Q t (jr D i) (jr U i) (initial D M i) (z i)
  have point := localPrice ht cap price hi d
  refine ⟨fun i => fare Q t (jr D i) (z i),r,Nat.mul_pos q (by omega),
    pf,af,ins,incP,?_,?_,fees⟩
  · exact fun i si => ⟨(point i si).1,(point i si).2.1,(point i si).2.2.1⟩
  have e : ∑ i ∈ S, (r i + t*z i) = Q*face S D U t (initial D M) := by
    rw [face,mul_sum]
    exact sum_congr rfl fun i si => (point i si).2.2.2
  rw [sum_add_distrib,←mul_sum] at e
  change V*t*(∑ i ∈ S,z i) ≤ 3*Q*X at budget
  change wallet S D U M a t V X at cash
  unfold wallet at cash
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<V)
  linarith only [congrArg (fun u => V*u*a) e,Nat.mul_le_mul_right a budget,Nat.mul_le_mul_left Q cash,
    Nat.zero_le (Q * slots S D t (initial D M) * a)]
