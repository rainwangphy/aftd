import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeMultiplesPowerBound

/-!
# odd_prime_power_principal_cuts

Topic: graphs   Node: e6387740dcb4

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. One inequality per target implies every principal intersection count in the divisibility matching.

Let n ≥ 32 be natural, S a finite set of primes and a a map on naturals sending S to primes. Put s = log(2)/log(2n). For each p in the image suppose the sum of r^(s−1) over r in S with a(r) = p is at most 1/p. Then for any subset P of the image, the number of i in Fin n such that for every p in P some r in S mapping to p divides 2i+1 is at most floor(n divided by the product of P).
-/

theorem odd_prime_power_principal_cuts {n : ℕ} (hn : 32 ≤ n)
    (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, r.Prime ∧ (a r).Prime)
    (cap : ∀ p ∈ S.image a,
      ∑ r ∈ S.filter (fun r => a r = p),
        (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1) ≤ 1 / p)
    (P : Finset ℕ) (hP : P ⊆ S.image a) :
    (Finset.univ.filter fun i : Fin n =>
      ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1).card ≤ n / ∏ p ∈ P, p := by
  let t := Real.log 2 / Real.log (2*(n:ℝ)) - 1
  let A (D : Finset ℕ) (d : ℕ) := Finset.univ.filter fun i : Fin n =>
    d ∣ 2*i.val+1 ∧ ∀ p ∈ D, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1
  have hp (p : ℕ) (h : p ∈ S.image a) : 0 < p := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact (pr _ hr).2.pos
  have est (D : Finset ℕ) (hD : D ⊆ S.image a) (d : ℕ) (hd : 0 < d)
      (cop : ∀ r ∈ S, a r ∈ D → d.Coprime r) :
      ((A D d).card : ℝ) ≤ (n:ℝ)*(d:ℝ)^t / ∏ p ∈ D, (p:ℝ) := by
    induction D using Finset.induction_on generalizing d with
    | empty =>
      simpa [A,t] using odd_prime_multiples_power_bound hn hd
    | @insert p D hnD ih =>
      have hm := hD (Finset.mem_insert_self p D)
      have sub : D ⊆ S.image a := fun _ hi => hD (Finset.mem_insert_of_mem hi)
      let G := S.filter (fun r => a r = p)
      have cover : A (insert p D) d ⊆ G.biUnion (fun r => A D (d*r)) := by
        intro i hi
        simp only [A,Finset.mem_filter,Finset.mem_univ,true_and] at hi
        obtain ⟨hdiv,all⟩ := hi
        obtain ⟨r,hr,heq,hdr⟩ := all p (Finset.mem_insert_self p D)
        have hc := cop _ hr (by rw [heq]; simp)
        refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,heq⟩,?_⟩
        simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨hc.mul_dvd_of_dvd_of_dvd hdiv hdr,fun q hq => all _ (Finset.mem_insert_of_mem hq)⟩
      let c := (n:ℝ)*(d:ℝ)^t / ∏ p ∈ D, (p:ℝ)
      have row (r : ℕ) (hr : r ∈ G) : ((A D (d*r)).card : ℝ) ≤ c*(r:ℝ)^t := by
        obtain ⟨hr,heq⟩ := Finset.mem_filter.mp hr
        have cg (q : ℕ) (hq : q ∈ S) (hqD : a q ∈ D) : (d*r).Coprime q := by
          apply Nat.Coprime.mul_left (cop q hq (Finset.mem_insert_of_mem hqD))
          apply (Nat.coprime_primes (pr _ hr).1 (pr _ hq).1).mpr
          intro h
          subst q
          exact hnD (heq ▸ hqD)
        refine (ih sub (d*r) (Nat.mul_pos hd (pr _ hr).1.pos) cg).trans_eq ?_
        rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
        unfold c
        ring
      have hc : 0 ≤ c := by unfold c; positivity
      calc
        _ ≤ ∑ r ∈ G, ((A D (d*r)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
        _ ≤ ∑ r ∈ G, c*(r:ℝ)^t := Finset.sum_le_sum row
        _ ≤ c*(1/p) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (cap p hm) hc
        _ = _ := by rw [Finset.prod_insert hnD]; unfold c; rw [mul_comm (p:ℝ),div_mul_eq_div_div]; ring
  have z := est P hP 1 (by decide) (by simp)
  have pp : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p h => hp p (hP h)
  simp only [A,one_dvd,true_and,Nat.cast_one,Real.one_rpow,mul_one] at z
  apply (Nat.le_div_iff_mul_le pp).mpr
  rw [← Nat.cast_prod] at z
  have pp' : (0:ℝ) < (∏ p ∈ P, p : ℕ) := by exact_mod_cast pp
  exact_mod_cast (le_div_iff₀ pp').mp z
