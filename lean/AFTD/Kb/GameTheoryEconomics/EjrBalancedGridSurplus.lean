import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrGridBalanceCap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_balanced_grid_surplus

Topic: social_choice   Node: 8d9ff41875c1

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

Use t−1 fresh rows below a quota and t seed columns, and take every row-column union. If the active set has tq+e voters and q is the quota, every prepaid scheme at every price scale has surplus at most (t−1)e in voter units.
-/

open Finset EJRPrepaid EJRThree

theorem ejr_balanced_grid_surplus {q e n a t K : ℕ} {S D : Finset (Fin n)}
    {X Y F P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (ds : D ⊆ S) (rows : X.biUnion id = S \ D) (cols : Y.biUnion id = D)
    (px : ∀ B ∈ X, ∀ C ∈ X, B ≠ C → Disjoint B C)
    (py : ∀ B ∈ Y, ∀ C ∈ Y, B ≠ C → Disjoint B C)
    (small : ∀ B ∈ X, a * B.card < n)
    (splitF : ∀ G ∈ F, ∃ B ∈ X, ∃ C ∈ Y, G = B ∪ C)
    (prod : ∀ B ∈ X, ∀ C ∈ Y, B ∪ C ∈ F)
    (hn : n = a*q) (ht : 4 ≤ t) (nx : X.card = t-1) (ny : Y.card = t)
    (size : S.card = t*q+e)
    (test : scheme S D F P a t K M c r) :
    (∑ i ∈ S, r i)*a ≤ K*(M.length*n + (D.card + S.card + (t-1)*e)*a) := by
  subst n
  have cap := ejr_grid_balance_cap ds rows cols px py small splitF prod test
  rw [nx,ny,mul_comm t (t-1),min_self,size] at cap
  rw [size]
  have one : t-1+1 = t := by omega
  have w := congrArg (fun z => z * K * a * (t*q+e)) one
  linarith only [cap,w]
