import AFTD.Prelude

/-!
# condorcet_oblivious_capacity

Topic: social_choice   Node: 854898030f6b

Provenance: helper lemma. OP-4157, IN-2930. Step in condorcet_oblivious_independent, the independent-input part of the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md.

Let n,k,R be natural numbers with 1 ≤ k ≤ 4 and n choose k equal to nR. Let t be a nonnegative real with 4t³ = 1. For ranks l ≤ a in Fin n with l at least n(t−t⁴)+4 we have (a+1−l)R ≤ a choose k.
-/

open Finset

theorem condorcet_oblivious_capacity (n k R : ℕ) (l : Fin n)
    (hk : 1 ≤ k) (hk' : k ≤ 4) (hR : n.choose k = n * R)
    (t : ℝ) (ht : 0 ≤ t) (hc : 4*t^3 = 1)
    (hl : (n:ℝ)*(t-t^4) + 4 ≤ l.val) (a : Fin n) (ha : l ≤ a) :
    (a.val + 1 - l.val) * R ≤ a.val.choose k := by
  have ht1 : t ≤ 1 := by
    by_contra! h
    nlinarith [one_le_pow₀ h.le (n:=3)]
  have hd : 0 ≤ t-t^4 := by nlinarith [congrArg (fun z : ℝ => z*t) hc]
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl4 : (4:ℝ) ≤ l.val := by linarith [mul_nonneg hn.le hd]
  have hl4' : 4 ≤ l.val := by exact_mod_cast hl4
  let u : ℝ := ((a.val + 1 - k : ℕ) : ℝ) / n
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    apply (div_le_one hn).mpr
    exact_mod_cast (show a.val + 1 - k ≤ n by omega)
  have hu2 : t - t^4 ≥ u - u^4 := by
    have hsq := mul_nonneg (sq_nonneg (u-t)) (show 0 ≤ u^2 + 2*u*t + 3*t^2 by positivity)
    nlinarith only [hsq, congrArg (fun z : ℝ => z*(u-t)) hc]
  have hu3 : (n:ℝ)*u = (a.val:ℝ)+1-k := by
    unfold u
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hlb : ((a.val + 1 - l.val : ℕ) : ℝ) ≤ u^k * n := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hkr : (k:ℝ) ≤ 4 := by exact_mod_cast hk'
    nlinarith only [hl, hu3, hkr, mul_le_mul_of_nonneg_left
      (show u-u^k ≤ t-t^4 by linarith [pow_le_pow_of_le_one hu hu1 hk']) hn.le]
  have hh : ((a.val + 1 - l.val : ℕ) : ℝ) * R ≤ (a.val.choose k : ℝ) := by
    calc
      _ ≤ (u^k * n) * R := mul_le_mul_of_nonneg_right hlb (by positivity)
      _ = u^k * (n.choose k : ℝ) := by rw [hR, Nat.cast_mul, mul_assoc]
      _ ≤ u^k * ((n:ℝ)^k / k.factorial) :=
        mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k n) (by positivity)
      _ = ((a.val + 1 - k : ℕ) : ℝ)^k / k.factorial := by
        rw [← mul_div_assoc, ← mul_pow, show u * n = _ from div_mul_cancel₀ _ hn.ne']
      _ ≤ _ := Nat.pow_le_choose k a.val
  exact_mod_cast hh
