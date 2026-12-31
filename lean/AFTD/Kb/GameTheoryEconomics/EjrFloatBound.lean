import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_float_bound

Topic: social_choice   Node: af668f652008

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. At the last ordinary hit use the full reserve tQ for that voter. At lower counts the existing local balance proof leaves enough space to raise the price by z.

At integer t≥4 let k,u be disjoint indicators for seed and ordinary status, with h≤t+1 and h+u≥1. For 0≤z≤Q, zero off ordinary voters and Q on ordinary voters at h≥t, price Q(t−1+k)+z and balance Q times raw minus tz are feasible at scale Qt. Raw is th on seeds and t+1−u+(t−1)h otherwise. The subtraction is exact in natural numbers.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

def raw (t k u h : ℕ) := if k=1 then t*h else t+(1-u)+(t-1)*h
def fare (Q t k z : ℕ) := ((t-1)+k)*Q + z
def bal (Q t k u h z : ℕ) := Q*raw t k u h - t*z

lemma hit_eq (ht : 4≤t) (k u h : ℕ) (hk : k≤1) :
    raw t k u (h+1) = raw t k u h + ((t-1)+min k 1) := by
  unfold raw
  split
  · next e => rw [e,mul_add];simp;omega
  next e =>
    rw [mul_add]
    by_cases k2 : k=0
    · simp [k2]; omega
    omega

lemma dominated {k u h : ℕ} (cap : h≤t+1) (mix : k+u≤1) (start : u=1 → h=0) :
    raw t k u h = EJRDues.value t k u h := by
  have v : h ≤ t+1-u := by by_cases e : u=1 <;> [have := start e;skip] <;> omega
  simp [raw,EJRDues.value,min_eq_left v]

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_bound {t Q k u h z : ℕ} (ht : 4≤t) (cap : h≤t+1)
    (mix : k+u≤1) (lower : 1≤h+u) (zq : z ≤ Q) (onlyU : u=0 → z=0)
    (last : u=1 → t≤h → z=Q) :
    fare Q t k z ≤ Q*t ∧ bal Q t k u h z ≤ Q*t*(1+h) ∧
    bal Q t k u h z + fare Q t k z*(t+1-h-u) + Q*t*u ≤ Q*t*(1+t) ∧
    bal Q t k u h z + t*z = Q*raw t k u h := by
  have eq : bal Q t k u h z + t*z = Q*raw t k u h := by
    refine Nat.sub_add_cancel ?_
    by_cases b : u=0
    · simp [onlyU b]
    have e : k ≠ 1 := by omega
    simp only [raw,if_neg e]
    linarith only [Nat.mul_le_mul_left t zq,Nat.zero_le (Q*(1-u)),Nat.zero_le (Q*(t-1)*h)]
  have price : fare Q t k z ≤ Q*t := by
    unfold fare
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · rw [add_zero]
      linarith only [zq,congrArg (· * Q) (Nat.sub_add_cancel (by omega : 1≤t))]
    simp [onlyU (by omega),Nat.sub_add_cancel (by omega : 1≤t),Nat.mul_comm]
  refine ⟨price,?_,?_,eq⟩
  · unfold bal
    apply le_trans (Nat.sub_le _ _)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold raw
    split
    · exact Nat.mul_le_mul_left _ (by omega)
    have h1 : 1-u ≤ h := by omega
    linarith only [h1,congrArg (· * h) (Nat.sub_add_cancel (by omega : 1≤t))]
  by_cases b : u=1 ∧ h=t+1
  · obtain ⟨rfl,rfl⟩ := b
    have e := last rfl (by omega)
    rw [show t+1-(t+1)-1=0 by omega]
    rw [raw,if_neg (by omega : k≠1),Nat.sub_self] at eq
    rw [e] at eq ⊢
    linarith only [eq,congrArg (fun v => Q*v*(t+1)) (Nat.sub_add_cancel (by omega : 1≤t)),
      Nat.zero_le Q]
  have e : h≤t+1-u := by omega
  have cash := (ejr_seed_dues_local ht cap mix lower).2.2
  have price2 : t-1+k ≤ EJRDues.fee t k u h := by
    unfold EJRDues.fee
    split <;> omega
  have same : EJRDues.value t k u h = raw t k u h := by
    simp [EJRDues.value,raw,min_eq_left e]
  rw [same] at cash
  unfold fare
  linarith only [eq,Nat.mul_le_mul_left Q cash,Nat.mul_le_mul_left Q
    (Nat.mul_le_mul_right (t+1-h-u) price2),Nat.mul_le_mul_left z
    (show t+1-h-u ≤ t by omega)]
