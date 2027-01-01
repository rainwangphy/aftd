import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSlotIndividual

/-!
# odd_prime_slot_total

Topic: graphs   Node: 89f4a20ced6c

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

For prime q, natural M and a finite set T of larger primes p with qp ≤ M, let d=M+1, m(p)=floor(M/p), w(p)=d/(p m(p)). Let S be the sum of reciprocals on T and L the part with p² > M. Then ∑w(p)²m(p)+2∑_{p<r}w(p)w(r)m(pr) over T is at most d(S+S²−L²+L/q).
-/

open Finset in
theorem odd_prime_slot_total {M q : ℕ} (hq : q.Prime)
    (T : Finset ℕ) (pr : ∀ r ∈ T, r.Prime ∧ q < r ∧ q*r ≤ M) :
    let d := (M:ℝ)+1
    let w := fun r : ℕ => d / ((r:ℝ) * ↑(M/r : ℕ))
    let S := ∑ r ∈ T, 1/(r:ℝ)
    let L := ∑ r ∈ T.filter (fun r => M < r*r), 1/(r:ℝ)
    (∑ p ∈ T, (w p ^ 2 * ↑(M/p : ℕ) + 2 * ∑ r ∈ T.filter (fun r => p < r),
      w p * w r * ↑(M/(p*r) : ℕ))) ≤ d*(S+S^2 - L^2 + L/q) := by
  intro d w
  let s := fun U : Finset ℕ => ∑ r ∈ U, 1/(r:ℝ)
  let l := fun U : Finset ℕ => ∑ r ∈ U.filter (fun r => M < r*r), 1/(r:ℝ)
  let f := fun (U : Finset ℕ) (p : ℕ) => w p ^ 2 * ↑(M/p : ℕ) +
    2 * ∑ r ∈ U.filter (fun r => p < r), w p * w r * ↑(M/(p*r) : ℕ)
  change (∑ p ∈ T,f T p) ≤ d*(s T+(s T)^2-(l T)^2+l T/q)
  induction T using Finset.induction_on_min with
  | empty => simp [s,l]
  | insert p T lt ih =>
    have hp := pr p (mem_insert_self p T)
    have pp : (0:ℝ)<p := by exact_mod_cast hp.1.pos
    have ts (r : ℕ) (h : r ∈ T) := pr r (mem_insert_of_mem h)
    have notin : p ∉ T := fun h => (lt p h).false
    have rest := ih ts
    have same (r : ℕ) (hr : r ∈ T) : f (insert p T) r = f T r := by
      unfold f
      rw [filter_insert,if_neg (lt r hr).asymm]
    have front : f (insert p T) p = w p ^ 2 * ↑(M/p : ℕ) +
        2 * ∑ r ∈ T, w p * w r * ↑(M/(p*r) : ℕ) := by
      unfold f
      rw [filter_insert,if_neg (lt_irrefl _),filter_eq_self.mpr lt]
    have se : s (insert p T) = 1/(p:ℝ)+s T := sum_insert notin
    rw [sum_insert notin, sum_congr rfl same,front,se]
    by_cases sm : p*p ≤ M
    · have lo := hq.two_le.trans_lt hp.2.1
      have step := odd_prime_slot_individual hp.1 lo sm T
        (fun r h => ⟨(ts r h).1,lt r h,(Nat.le_mul_of_pos_left _ hq.pos).trans (ts r h).2.2⟩)
      have leq : l (insert p T) = l T := by
        unfold l
        rw [filter_insert,if_neg (not_lt.mpr sm)]
      dsimp only at step
      rw [← mul_sum] at step
      rw [leq]
      change w p ^ 2 * ↑(M/p : ℕ) + 2 * ∑ r ∈ T, w p * w r * ↑(M/(p*r) : ℕ) ≤
        d*(1/(p:ℝ)+(1/(p:ℝ))^2+2*(1/p*s T)) at step
      linarith only [step,rest]
    have big : M < p*p := lt_of_not_ge sm
    have leq : l (insert p T) = s (insert p T) := by
      unfold l s
      rw [filter_eq_self.mpr]
      intro r hr
      have le : p ≤ r := (mem_insert.mp hr).elim (fun h => h.ge) (fun h => (lt _ h).le)
      exact big.trans_le (Nat.mul_le_mul le le)
    have leq' : l T = s T := by
      unfold l s
      rw [filter_eq_self.mpr (fun r h => big.trans_le (Nat.mul_le_mul (lt _ h).le (lt _ h).le))]
    have none : (∑ r ∈ T, w p * w r * ↑(M/(p*r) : ℕ)) = 0 := by
      apply sum_eq_zero
      intro r hr
      rw [Nat.div_eq_of_lt (big.trans_le (Nat.mul_le_mul_left p (lt r hr).le)),Nat.cast_zero,mul_zero]
    let m := M/p
    have mlo : (q:ℝ) ≤ m := by exact_mod_cast (Nat.le_div_iff_mul_le hp.1.pos).mpr hp.2.2
    have qp : (0:ℝ)<q := by exact_mod_cast hq.pos
    have mp := qp.trans_le mlo
    have full : d ≤ p*((m:ℝ)+1) := by
      unfold d m
      exact_mod_cast (show M+1 ≤ p*(M/p+1) from Nat.lt_mul_div_succ M hp.1.pos)
    have dp : 0 < d := by unfold d; positivity
    have cost : w p ^ 2 * (m:ℝ) ≤ d*(1/(p:ℝ)+(1/(p:ℝ))/q) := by
      have wle : w p ≤ 1+1/(q:ℝ) := by
        apply le_trans (b:=1+1/(m:ℝ)) _ (add_le_add le_rfl (one_div_le_one_div_of_le qp mlo))
        change d/(p*(m:ℝ)) ≤ _
        rw [div_le_iff₀ (mul_pos pp mp)]
        field_simp
        linarith only [full]
      have wmul : w p * (m:ℝ) = d/p := by
        change d/(p*(m:ℝ)) * m = _
        field_simp
      rw [sq,mul_assoc,wmul]
      exact (mul_le_mul_of_nonneg_right wle (by positivity : 0 ≤ d/p)).trans_eq (by ring)
    rw [none,leq,se]
    rw [leq'] at rest
    unfold m at cost
    rw [mul_zero,add_zero]
    exact (add_le_add cost rest).trans_eq (by ring)
