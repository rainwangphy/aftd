import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoCommonOrders
import AFTD.Kb.Tcs.UlamNearlyCompleteOrder
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamFourOrderStar
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_two_dense_orders

Topic: combinatorics   Node: 4fdf9d23d35d

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let t≥5 be natural, Q a pool of t+1 labels in Fin n and F a family satisfying UBound.Anti F (n−t). Suppose a,b are words in F with different orders on Q. For each p among a,b assume n.descFactorial (n−Q.card) is strictly less than (F ∩ UBound.cylinder p (Finset.univ ∖ Q)).card + (t−1)^(n−Q.card). Then F.card ≤ n.descFactorial (n−t). Also if F.card = n.descFactorial (n−t), there are x in Q and a word p with F = UBound.cylinder p (Finset.univ ∖ Q.erase x).
-/

open UBound Finset

theorem ulam_two_dense_orders {n t : ℕ} (ht : 5 ≤ t)
    (Q : Pool n) (size : Q.card = t+1) (F : Fam n) (ha : Anti F (n-t))
    (a b : Word n) (_af : a ∈ F) (bf : b ∈ F) (diff : ¬Same a b Q)
    (first : n.descFactorial (n-Q.card) <
      (F ∩ cylinder a (univ \ Q)).card + (t-1)^(n-Q.card))
    (second : n.descFactorial (n-Q.card) <
      (F ∩ cylinder b (univ \ Q)).card + (t-1)^(n-Q.card)) :
    F.card ≤ n.descFactorial (n-t) ∧ (F.card = n.descFactorial (n-t) →
      ∃ x ∈ Q, ∃ p : Word n, F = cylinder p (univ \ Q.erase x)) := by
  have one := ulam_nearly_complete_order (by omega) Q size F ha a first
  have two := ulam_nearly_complete_order (by omega) Q size F ha b second
  have small := ulam_two_common_orders Q (by omega) a b diff (one b bf) F one two
  exact ulam_twice_order_anticode (by omega) Q size F ha (by omega)
