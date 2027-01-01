import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_packed_gram_bound

Topic: combinatorics   Node: 8f9ea7e6e209

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Verifying the upper bound on a pivot deletion in not_ulam_no_drop_projection_sum. Experiments 97319, 97329 and 97332.

A set of vectors passing a packed Gram certificate has size less than d. Each shifted vector has k nonnegative base-b digits bounded by u, with forward and reverse encodings and given digit sum. The test certifies an upper bound strictly below (d−1)m on squared norms and strictly below −m on pairwise scalar products after subtracting c from each digit.
-/

namespace UDot
open Finset

/-- Digits in both directions, their sum and a bound on each digit. -/
def valid (b u : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, r, s => p == 0 && r == 0 && s == 0
  | k+1, p, r, s => (p % b == r / b^k) && decide (p % b ≤ u) &&
      decide (p % b ≤ s) && valid b u k (p / b) (r % b^k) (s - p % b)

def digit (b : ℕ) (p i : ℕ) := p / b^i % b

variable {k p q r t s v b u : ℕ}

lemma step (h : valid b u (k+1) p r s) :
    p % b = r / b^k ∧ p % b ≤ u ∧ p % b ≤ s ∧
    valid b u k (p / b) (r % b^k) (s - p % b) := by
  simpa only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using h

lemma next_digit (b p i : ℕ) : digit b p (i+1) = digit b (p / b) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

lemma total (h : valid b u k p r s) :
    ∑ i ∈ range k, digit b p i = s := by
  induction k generalizing p r s with
  | zero => simp [valid] at h; simp [h.2]
  | succ k ih =>
    obtain ⟨_,_,hs,hv⟩ := step h
    rw [sum_range_succ']
    simp only [next_digit,ih hv]
    simpa [digit] using Nat.sub_add_cancel hs

-- Terms of degree below k can only increase the middle coefficient.
-- Bound the entire residue to exclude a carry past it.
lemma product (hb : 0 < b) (h : valid b u k p r s) (g : valid b u k q t v) :
    ∃ z y : ℕ, p * t = z + b ^ k * y ∧
      z ≤ b^(k-1) * (k * (u*u+u)) ∧
      b^(k-1) * (∑ i ∈ range k, digit b p i * digit b q i) ≤ z := by
  induction k generalizing p q r t s v with
  | zero =>
    simp [valid] at h
    exact ⟨0,0,by simp [h.1.1],by simp,by simp⟩
  | succ k ih =>
    obtain ⟨_,hp,_,hv⟩ := step h
    obtain ⟨eq,hq,_,gv⟩ := step g
    obtain ⟨z,y,rep,cap,lo⟩ := ih hv gv
    have scale : b * z ≤ b^k * (k * (u*u+u)) ∧
        b^k * (∑ i ∈ range k, digit b (p/b) i * digit b (q/b) i) ≤ b * z := by
      cases k with
      | zero => simp at cap; simp [cap]
      | succ k =>
        rw [Nat.succ_sub_one] at cap lo
        rw [pow_succ',mul_assoc,mul_assoc]
        exact ⟨Nat.mul_le_mul_left b cap,Nat.mul_le_mul_left b lo⟩
    refine ⟨b * z + b^k * (p%b * (q%b)) + p%b * (t % b^k), y + p/b * (q%b), ?_, ?_, ?_⟩
    · have e : t = t % b^k + b^k * (q%b) := by rw [eq,Nat.mod_add_div]
      calc
        p * t = (p%b) * t + b * (p/b) * t := by rw [← add_mul, Nat.mod_add_div]
        _ = (p%b) * (t % b^k + b^k * (q%b)) +
              b * ((p/b) * (t % b^k) + (p/b) * (b^k * (q%b))) := by
            rw [← mul_add, ← e, mul_assoc b]
        _ = _ := by rw [rep, pow_succ]; ring
    · rw [Nat.succ_sub_one]
      calc
        _ ≤ b^k * (k * (u*u+u)) + b^k * (u*u) + u * b^k :=
          Nat.add_le_add (Nat.add_le_add scale.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hq)))
            (Nat.mul_le_mul hp (Nat.mod_lt _ (pow_pos hb _)).le)
        _ = _ := by ring
    · rw [Nat.succ_sub_one,sum_range_succ']
      simp only [next_digit]
      rw [show digit b p 0 = p % b by simp [digit],show digit b q 0 = q % b by simp [digit],
        mul_add]
      exact (Nat.add_le_add_right scale.2 _).trans (Nat.le_add_right _ _)

def raw (b k p t : ℕ) := p*t / b^(k-1) % b

lemma dot_le (hb : 0 < b) (hk : 0 < k) (room : k*(u*u+u) < b)
    (h : valid b u k p r s) (g : valid b u k q t v) :
    (∑ i ∈ range k, digit b p i * digit b q i) ≤ raw b k p t := by
  obtain ⟨z,y,eq,cap,lo⟩ := product hb h g
  have e : b^(k-1) * b = b^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  have small : z < b^k := lt_of_le_of_lt cap
    ((Nat.mul_lt_mul_of_pos_left room (pow_pos hb _)).trans_eq e)
  rw [raw,← Nat.mod_mul_right_div_self,e,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact (Nat.le_div_iff_mul_le (pow_pos hb _)).mpr (by rwa [mul_comm])

def bound (b k c m d p t s v : ℕ) (diag : Bool) : Bool :=
  decide (raw b k p t + k*c*c + m < (s+v)*c + if diag then d*m else 0)

lemma lower (hb : 0 < b) (hk : 0 < k) (room : k*(u*u+u) < b)
    (h : valid b u k p r s) (g : valid b u k q t v)
    {c m d : ℕ} {diag : Bool} (test : bound b k c m d p t s v diag) :
    (∑ i ∈ range k, ((digit b p i : ℤ) - c) * ((digit b q i : ℤ) - c)) <
      (if diag then (d:ℤ)*m else 0) - m := by
  unfold bound at test
  have le := dot_le hb hk room h g
  have tr := of_decide_eq_true test
  have lt : (∑ i ∈ range k, digit b p i * digit b q i) + k*c*c + m <
      (s+v)*c + if diag then d*m else 0 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right le _) _) tr
  have lt' : (∑ i ∈ range k, (digit b p i : ℤ) * digit b q i) + (k:ℤ)*c*c + m <
      ((s:ℤ)+v)*c + if diag then (d:ℤ)*m else 0 := by exact_mod_cast lt
  have a : (∑ i ∈ range k, (digit b p i : ℤ)) = s := by exact_mod_cast total h
  have e : (∑ i ∈ range k, (digit b q i : ℤ)) = v := by exact_mod_cast total g
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,a,e,sum_const,card_range,
    nsmul_eq_mul]
  linarith only [lt']

end UDot

open UDot Finset

theorem ulam_packed_gram_bound {α : Type} [DecidableEq α] (S : Finset α)
    (b k u c m d : ℕ) (p r s : α → ℕ)
    (hb : 0 < b) (hk : 0 < k) (hd : 0 < d) (room : k*(u*u+u) < b)
    (rows : ∀ i ∈ S, valid b u k (p i) (r i) (s i))
    (test : ∀ i ∈ S, ∀ j ∈ S, bound b k c m d (p i) (r j) (s i) (s j) (i == j)) :
    S.card < d := by
  by_contra! bad
  have ne := card_pos.mp (hd.trans_le bad)
  let w (i : α) (a : ℕ) := (digit b (p i) a : ℤ) - c
  have lo : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ a ∈ range k, w i a * w j a := by
    simp_rw [show ∀ i, (∑ j ∈ S, ∑ a ∈ range k, w i a * w j a) =
        (∑ a ∈ range k, ∑ j ∈ S, w i a * w j a) from fun i => sum_comm]
    rw [sum_comm]
    refine sum_nonneg fun a _ => ?_
    rw [← sum_mul_sum]
    exact mul_self_nonneg _
  have hi : (∑ i ∈ S, ∑ j ∈ S, ∑ a ∈ range k, w i a * w j a) <
      ∑ i ∈ S, ∑ j ∈ S, ((if i = j then (d:ℤ)*m else 0) - m) := by
    refine sum_lt_sum_of_nonempty ne fun i hi => sum_lt_sum_of_nonempty ne fun j hj => ?_
    simpa only [beq_iff_eq,w] using lower hb hk room (rows i hi) (rows j hj) (test i hi j hj)
  have le : (d:ℤ) ≤ S.card := by exact_mod_cast bad
  apply (not_lt_of_ge (b:=(0:ℤ)) (a:=(0:ℤ)) le_rfl)
  refine lt_of_lt_of_le (lo.trans_lt hi) (sum_nonpos fun i hi => ?_)
  rw [sum_sub_distrib,sum_ite_eq,if_pos hi,sum_const,nsmul_eq_mul]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _))
