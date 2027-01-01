import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteSlotSecondMoment
import AFTD.Kb.Tcs.OddPrimeSlotSpecial
import AFTD.Kb.Tcs.OddPrimeSlotConclusion
import AFTD.Kb.Tcs.OddPrimeSlotTotal

/-!
# odd_prime_slot_moment

Topic: graphs   Node: d56cc56cafb8

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

For a finite nonempty set P of primes with least prime q and qp ≤ M for each p in P, let s be its reciprocal sum. If W counts the integers in [1,M] divisible by any p in P, then (M+1)s < (W+1)(1+s).
-/

open Finset in
theorem odd_prime_slot_moment {M q : ℕ} (hq : q.Prime) (P : Finset ℕ) (mem : q ∈ P)
    (pr : ∀ p ∈ P, p.Prime ∧ q ≤ p ∧ q*p ≤ M) :
    let s := ∑ p ∈ P, 1/(p:ℝ)
    ((M:ℝ)+1)*s <
      ((((range M).filter fun i => ∃ p ∈ P, p ∣ i+1).card:ℝ)+1)*(1+s) := by
  intro s
  let d := (M:ℝ)+1
  let w := fun r : ℕ => d / ((r:ℝ) * ↑(M/r : ℕ))
  let T := P.erase q
  let S := ∑ p ∈ T, 1/(p:ℝ)
  let L := ∑ p ∈ T.filter (fun p => M < p*p), 1/(p:ℝ)
  let b := fun (U : Finset ℕ) (p : ℕ) => w p^2 * ↑(M/p : ℕ) +
    2 * ∑ r ∈ U.filter (fun r => p < r), w p * w r * ↑(M/(p*r) : ℕ)
  let m := M/q
  have qp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have qd : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have qm : (q:ℝ) ≤ m := by exact_mod_cast
    (show q ≤ M/q from (Nat.le_div_iff_mul_le hq.pos).mpr (pr _ mem).2.2)
  have mp := qp.trans_le qm
  have dp : 0 < d := by unfold d; positivity
  have dm : d ≤ (q:ℝ)*(m+1) := by
    unfold d m
    exact_mod_cast (show M+1 ≤ q*(M/q+1) from Nat.lt_mul_div_succ M hq.pos)
  have sn : 0 ≤ S := by unfold S; positivity
  have eq : s = 1/(q:ℝ)+S := (add_sum_erase P _ mem).symm
  have sp : 0 < s := by rw [eq]; positivity
  have row (p : ℕ) (h : p ∈ P) : w p * ↑(M/p : ℕ) = d * (1/(p:ℝ)) := by
    have pp := (pr _ h).1.pos
    have le := (Nat.le_mul_of_pos_left p hq.pos).trans (pr _ h).2.2
    have cnt : (0:ℝ) < (M/p : ℕ) := by exact_mod_cast Nat.div_pos le pp
    unfold w
    field_simp
  have ts : T ⊆ P := erase_subset _ _
  have pt (r : ℕ) (h : r ∈ T) : r.Prime ∧ q < r ∧ q*r ≤ M := by
    obtain ⟨pp,le,sq⟩ := pr r (ts h)
    exact ⟨pp,lt_of_le_of_ne le (mem_erase.mp h).1.symm,sq⟩
  have first (r : ℕ) (h : r ∈ T) := (pt _ h).2.1
  have wl : w q ≤ 1+1/(m:ℝ) := by
    change d / ((q:ℝ)*m) ≤ _
    apply (div_le_iff₀ (mul_pos qp mp)).mpr
    exact dm.trans_eq (by field_simp)
  have wn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have diag : w q ^ 2 * ↑(M/q : ℕ) = w q * d * (1/(q:ℝ)) := by
    rw [sq,mul_assoc,row q mem,mul_assoc]
  have cross : (∑ r ∈ T, w q*w r*↑(M/(q*r) : ℕ)) ≤ w q*d*(1/(q:ℝ))*S := by
    unfold S
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have div : (↑(M/(q*r) : ℕ) : ℝ) ≤ (↑(M/r : ℕ) : ℝ)/q := by
      rw [mul_comm q r,← Nat.div_div_eq_div_mul]
      exact Nat.cast_div_le
    refine (mul_le_mul_of_nonneg_left div (mul_nonneg (wn q) (wn r))).trans_eq ?_
    rw [← mul_div_assoc,mul_assoc (w q) (w r),row r (ts hr)]
    ring
  have head : b P q ≤ d*(1/(q:ℝ)+2*(1/(q:ℝ))*S) + d*((1+2*S)/(q*m)) := by
    have fi : P.filter (fun r => q < r) = T := by
      ext r
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,lt_of_le_of_ne (pr _ h.2).2.1 h.1.symm⟩⟩
    unfold b
    rw [fi,diag]
    have mul := mul_le_mul_of_nonneg_right wl
      (show 0 ≤ d*(1/(q:ℝ))*(1+2*S) by positivity)
    refine le_trans ?_ (mul.trans_eq ?_)
    · linarith only [cross]
    · field_simp
      <;> ring
  have same (p : ℕ) (h : p ∈ T) : b P p = b T p := by
    have fl : P.filter (fun r => p < r) = T.filter (fun r => p < r) := by
      ext r
      rw [mem_filter,mem_filter,mem_erase]
      exact ⟨fun x => ⟨⟨((first p h).trans x.2).ne',x.1⟩,x.2⟩,fun x => ⟨x.1.2,x.2⟩⟩
    unfold b
    rw [fl]
  have rest : (∑ p ∈ T,b T p) ≤ d*(S+S^2-L^2+L/q) := odd_prime_slot_total hq T pt
  have special := odd_prime_slot_special (L:=L) qd qm dp dm sn
  have est : (∑ p ∈ P,b P p) ≤ d*(s+s^2) + (1+s)^2 := by
    rw [← add_sum_erase P (b P) mem,show P.erase q = T from rfl,sum_congr rfl same,eq]
    refine (add_le_add head rest).trans ?_
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl special.le)
    field_simp
    <;> ring
  have cs := finite_slot_second_moment M P w (fun p h => (pr _ h).1)
  rw [sum_congr rfl row,← mul_sum] at cs
  exact odd_prime_slot_conclusion dp (Nat.cast_nonneg _) sp
    (cs.trans (mul_le_mul_of_nonneg_left est (Nat.cast_nonneg _)))
