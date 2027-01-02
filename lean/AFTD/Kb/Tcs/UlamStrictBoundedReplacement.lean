import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFlatReplacementBound
import AFTD.Kb.Tcs.UlamBoundedOrderCost
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamHeadProjection
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_strict_bounded_replacement

Topic: combinatorics   Node: d3cfcaa8a9fa

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

For 2 ≤ t ≤ n let J be a largest anticode at diameter n−t. Suppose F satisfies UShadow.Flat m F J, 2 m! times UShadow.pay m t is less than n, |J| ≤ |F| + UShadow.slack m times (n−1)! and t! times the maximum number of occupied t-layouts of F is at most |F| + (t+1)(n−1)!. Then every UShadow.Move t F C P H with |C| ≤ m strictly decreases the score (t+1)|F| minus the maximum number of occupied t-layouts.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
namespace UShadow

lemma compare_cost {f h l r t d T w : ℕ} 
    (cost : w + d*h ≤ d*(r*T))
    (budget : d*((t+1)*T*h + l*T) < d*((t+1)*T*f + h) + w) :
    (t+1)*h + l < (t+1)*f + r := by
  by_contra! bad
  have v := Nat.mul_le_mul_left d (Nat.mul_le_mul_right T bad)
  linarith only [cost,budget,v]

def slack (m : ℕ) := 2*m*m.factorial+2

def pay (m t : ℕ) := (t+1)*t.factorial*slack m + (t+1)

lemma strict_pay {n t m e f j l : ℕ} (_tn : t ≤ n)
    (large : 2*m.factorial*pay m t < n) (close : j ≤ f + slack m * (n-1).factorial)
    (layout : l*t.factorial ≤ f + (t+1)*(n-1).factorial) (ej : e ≤ j)
    (i : Fin n) :
    2*m.factorial*((t+1)*t.factorial*e + l*t.factorial) <
      2*m.factorial*((t+1)*t.factorial*f + e) + n.factorial := by
  have b := Nat.mul_lt_mul_of_pos_right large (Nat.factorial_pos (n-1))
  rw [scale i] at b
  have payle : (t+1)*t.factorial*e + l*t.factorial ≤
      (t+1)*t.factorial*f + e + pay m t * (n-1).factorial := by
    have g : 1 ≤ (t+1)*t.factorial :=
      Nat.mul_pos (by omega) (Nat.factorial_pos _)
    have z := Nat.mul_le_mul_left ((t+1)*t.factorial-1) (ej.trans close)
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at z
    have h1 := Nat.le_mul_of_pos_left e g
    have h2 := Nat.le_mul_of_pos_left (f + slack m * (n-1).factorial) g
    unfold pay
    rw [add_mul _ (t+1) (n-1).factorial,mul_assoc ((t+1)*t.factorial)]
    rw [mul_add] at z h2
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2*m.factorial) payle)
  rw [mul_add,← mul_assoc (2*m.factorial) (pay m t)]
  exact Nat.add_lt_add_left b _
end UShadow

theorem ulam_strict_bounded_replacement {n t m : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (F J : Fam n) (mx : Largest t J) (flat : Flat m F J)
    (large : 2*m.factorial*pay m t < n)
    (close : J.card ≤ F.card + slack m * (n-1).factorial)
    (layout : occupied t F * t.factorial ≤ F.card + (t+1)*(n-1).factorial) :
    Strict t m F := by
  intro C cm P H w
  have cap := ulam_flat_replacement_bound ht F J P H mx flat C cm w
  have cost := ulam_bounded_order_cost ht tn J F P H mx.1 flat C cm w.1 w.2.1 w.anti w.2.2.1 w.2.2.2.1
  have b := strict_pay tn large close layout cap ⟨0,by omega⟩
  exact compare_cost cost b
