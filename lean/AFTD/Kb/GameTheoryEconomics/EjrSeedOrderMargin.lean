import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_order_margin

Topic: social_choice   Node: c43c717a07f1

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Arithmetic of experiments 95034–35 for the particular two-list rule. The incidence order is described in the campaign record.

At t=4 the rolling example with quota 32l and seed packet 6l−2 has seed share below 3/16. Its full and ordered partial budgets are negative, whereas selectively filling only one mark gives positive margin.
-/

set_option maxHeartbeats 1200000

theorem ejr_seed_order_margin (l s q r m g y : ℕ) (hl : 0<l)
    (size : q=32*l) (mass : s+2=6*l) (marks : r=3*l) (packs : m=4*l)
    (gap : g+s=8*l) (overlap : y+1=g) :
    16*s < 3*q ∧ m*s < r*(8*l) ∧
    r*q < 3*m*g+3*(3*m-4)*y ∧
    r*(8*l) < m*s+(r-1)*q := by
  have step : 3*m-4+4=3*m := by omega
  have prev : r-1+1=r := by omega
  have ts : s+2=6*l := mass
  have tg : g=2*l+2 := by omega
  have ty : y=2*l+1 := by omega
  rw [tg,ty]
  refine ⟨by omega,?_,?_,?_⟩
  · rw [packs,marks]
    linarith only [hl,congrArg (fun k => k*l) ts]
  · rw [size,marks]
    rw [packs] at step ⊢
    linarith only [step,congrArg (fun k => k*l) step,hl]
  rw [packs,marks,size]
  rw [marks] at prev
  nlinarith only [congrArg (fun k => k*l) ts,congrArg (fun k => k*l) prev,
    hl,Nat.mul_le_mul_left l (show 1 ≤ l from hl)]
