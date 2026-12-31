import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatDyadic
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_float_shift

Topic: social_choice   Node: d19c50a4eec9

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Lower the shift by one until the price rises fit. The bank decreases by exactly the sum of the new rises, at least half the old sum.

For a natural function f and shift d define the rise at h>0 as f(d+h) and the energy as the sum of f at indices below d+h. Both are zero at zero hits. The bank is total energy on ordinary fresh voters. Suppose f grows at most twofold per step. For integers 0≤d≤b and W,R≥0, assume twice W times the bank plus (b−d)R is at most bR. One can decrease d, possibly by zero, so W times the sum of rises on ordinary fresh voters is at most R, without increasing the preceding expression.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

def boost (U : Finset (Fin n)) (f : ℕ → ℕ) (d : ℕ) (h : Fin n → ℕ) (i : Fin n) :=
  jr U i * rise f d (h i)
def bank (S U : Finset (Fin n)) (f : ℕ → ℕ) (d : ℕ) (h : Fin n → ℕ) :=
  ∑ i ∈ S, jr U i * energy f d (h i)

lemma bankInc (S U : Finset (Fin n)) (f : ℕ → ℕ) (d : ℕ) (h : Fin n → ℕ) :
    bank S U f (d+1) h = bank S U f d h + ∑ i ∈ S, boost U f d h i := by
  simp only [bank,stepDown,mul_add,sum_add_distrib,boost]

lemma boundBoost (S U : Finset (Fin n)) (f : ℕ → ℕ)
    (slow : ∀ j, f (j+1) ≤ 2*f j) (d : ℕ) (h : Fin n → ℕ) :
    ∑ i ∈ S, boost U f (d+1) h i ≤ 2 * ∑ i ∈ S, boost U f d h i := by
  rw [mul_sum]
  refine sum_le_sum fun i si => ?_
  by_cases z : h i=0
  · simp [boost,rise,z]
  simp only [boost,rise,if_neg z,show d+1+h i=d+h i+1 by omega]
  linarith only [Nat.mul_le_mul_left (jr U i) (slow (d+h i))]

lemma firstBoost (S U : Finset (Fin n)) (f : ℕ → ℕ)
    (slow : ∀ j, f (j+1) ≤ 2*f j) (h : Fin n → ℕ) :
    ∑ i ∈ S, boost U f 0 h i ≤ 2 * bank S U f 0 h := by
  unfold bank
  rw [mul_sum]
  refine sum_le_sum fun i si => ?_
  cases e : h i with
  | zero => simp [boost,energy,e,rise]
  | succ v =>
    simp only [boost,energy,e,rise,Nat.succ_ne_zero,if_false,zero_add,sum_range_succ]
    linarith only [Nat.mul_le_mul_left (jr U i) (slow v),
      Nat.zero_le (jr U i * ∑ j ∈ range v, f j)]

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_shift {n b d : ℕ} (S U : Finset (Fin n)) (f : ℕ → ℕ)
    (slow : ∀ j, f (j+1) ≤ 2*f j) (h : Fin n → ℕ) (W R : ℕ)
    (db : d≤b) (cost : 2*W*bank S U f d h + (b-d)*R ≤ b*R) :
    ∃ j≤d, W*(∑ i ∈ S, boost U f j h i) ≤ R ∧
      2*W*bank S U f j h + (b-j)*R ≤ 2*W*bank S U f d h + (b-d)*R := by
  induction d with
  | zero =>
    refine ⟨0,le_rfl,?_,le_rfl⟩
    rw [Nat.sub_zero] at cost
    linarith only [cost,Nat.zero_le R,Nat.mul_le_mul_left W (firstBoost S U f slow h)]
  | succ d ih =>
    by_cases stop : W*(∑ i ∈ S, boost U f (d+1) h i) ≤ R
    · exact ⟨d+1,le_rfl,stop,le_rfl⟩
    have le : 2*W*bank S U f d h + (b-d)*R ≤ 2*W*bank S U f (d+1) h + (b-(d+1))*R := by
      rw [bankInc]
      have e : b-d=b-(d+1)+1 := by omega
      linarith only [Nat.mul_le_mul_left W (boundBoost S U f slow d h),
        congrArg (· * R) e,lt_of_not_ge stop]
    obtain ⟨j,l,s,v⟩ := ih (by omega) (le.trans cost)
    exact ⟨j,by omega,s,v.trans le⟩
