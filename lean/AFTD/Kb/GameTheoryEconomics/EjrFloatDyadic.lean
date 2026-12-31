import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_float_dyadic

Topic: social_choice   Node: a10d0d6a1214

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Take powers of two capped at 2^t, with the initial shift t−⌊t/4⌋. Sum a finite geometric series.

For natural t,V such that 32tV≤2^⌊t/4⌋ there are natural b,Q,I and a function f from naturals to naturals bounded by Q>0, equal to Q from index t on, growing at most twofold in one step. The sum of f through b is at most I, with 3t≤4b and 16tVI≤Q.
-/

namespace EJRFloat
open Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {f : ℕ → ℕ}

def rise (f : ℕ → ℕ) (d v : ℕ) : ℕ := if v=0 then 0 else f (d+v)
def energy (f : ℕ → ℕ) (d v : ℕ) : ℕ := if v=0 then 0 else ∑ j ∈ range (d+v), f j

lemma stepDown (f : ℕ → ℕ) (d v : ℕ) :
    energy f (d+1) v = energy f d v + rise f d v := by
  by_cases e : v=0
  · simp [e,energy,rise]
  simp only [energy,rise,if_neg e,show d+1+v=d+v+1 by omega,sum_range_succ]

lemma stepUp (f : ℕ → ℕ) (db : d ≤ b) (init : ∑ j ∈ range (b+1), f j ≤ I)
    (v : ℕ) : energy f d (v+1) ≤ energy f d v + rise f d v + I := by
  by_cases e : v=0
  · simp only [energy,rise,e,zero_add,if_pos,one_ne_zero]
    exact le_trans (sum_le_sum_of_subset (range_mono (by omega))) init
  simp only [energy,rise,if_neg e,Nat.succ_ne_zero,if_false,← add_assoc,sum_range_succ]
  omega

def dy (t j : ℕ) := min (2^t) (2^j)

lemma dy_le (t j : ℕ) : dy t (j+1) ≤ 2 * dy t j := by
  unfold dy
  rw [pow_succ]
  omega

lemma dySum (t b : ℕ) : ∑ j ∈ range b, dy t j < 2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,pow_succ]
    have e : dy t b ≤ 2^b := min_le_right _ _
    omega


end EJRFloat
open EJRFloat Finset
set_option maxHeartbeats 1500000

theorem ejr_float_dyadic {t V : ℕ} (hb : 32*t*V ≤ 2^(t/4)) :
    ∃ (b Q I : ℕ) (f : ℕ → ℕ), 3*t≤4*b ∧ 0<Q ∧
      (∀ j, f j ≤ Q) ∧ (∀ j, t≤j → f j=Q) ∧ (∀ j, f (j+1) ≤ 2*f j) ∧
      (∑ j ∈ range (b+1), f j ≤ I) ∧ 16*t*V*I ≤ Q := by
  let z := t/4
  have l : z≤t := by unfold z;omega
  have k : 32*t*V ≤ 2^z := hb
  refine ⟨t-z,2^t,2^(t-z+1),dy t,by unfold z;omega,by positivity,
    fun _ => min_le_left _ _,?_,dy_le t,(dySum _ _).le,?_⟩
  · intro j hj
    exact min_eq_left (Nat.pow_le_pow_right (by decide) hj)
  rw [pow_succ]
  have ez : 2^z * 2^(t-z) = 2^t := by rw [←pow_add, Nat.add_sub_of_le (by omega)]
  linarith only [Nat.mul_le_mul_right (2^(t-z)) k,ez]
