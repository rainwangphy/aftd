import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePrimeWeightedCut
import AFTD.Kb.Tcs.OddPrimeMultiplesPowerBound
import AFTD.Kb.Tcs.OddPrimeDiscountProduct

/-!
# odd_prime_power_discount_count

Topic: graphs   Node: fff45aadae00

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let n ≥ 32 and H ≥ 2. For a map a on a finite set S of primes assume each group p has sum of r^(log(2)/log(2n)−1) at most (1−1/max(H,p))/p. For every subset P of the image and p in P the number of integers i in [0,n) with a divisor of 2i+1 in each group of P is at most n(1−1/max(H,p)) divided by the product over P.
-/

theorem odd_prime_power_discount_count {n H : ℕ} (hn : 32 ≤ n) (hH : 2 ≤ H)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, r.Prime)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p),
      (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ (1-1/max (H:ℝ) (p:ℝ))/p)
    (P : Finset ℕ) (hP : P ⊆ S.image a) (p : ℕ) (hp : p ∈ P) :
    (((Finset.range n).filter fun i =>
      ∀ q ∈ P, ∃ r ∈ S, a r = q ∧ r ∣ 2*i+1).card:ℝ) ≤
      n*((1 - 1/max (H:ℝ) (p:ℝ))/↑(∏ q ∈ P,q : ℕ)) := by
  let c := fun p : ℕ => (1 - 1/max (H:ℝ) (p:ℝ))/p
  let t := Real.log 2 / Real.log (2*(n:ℝ)) - 1
  let w := fun r : ℕ => (r:ℝ)^t
  have cp (p : ℕ) (hp : p ∈ S.image a) : 0 ≤ c p :=
    le_trans (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (cap _ hp)
  have step (d : ℕ) (_ : 0 < d) (r : ℕ) (_ : r ∈ S) :
      (n:ℝ)*w (d*r) ≤ n*w d*w r := by
    dsimp only [w]
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_assoc]
  have base (d : ℕ) (hd : 0 < d) :
      (∑ _i ∈ (Finset.range n).filter (fun i => d ∣ 2*i+1), (1:ℝ)) ≤ (n:ℝ)*w d := by
    have eq : ((Finset.range n).filter (fun i => d ∣ 2*i+1)).card =
        (Finset.univ.filter (fun i : Fin n => d ∣ 2*i.val+1)).card := by
      symm
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,(Finset.mem_filter.mp hi).2⟩
      · exact fun _ _ _ _ e => Fin.ext e
      · intro i hi
        obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hi
        exact ⟨⟨i,Finset.mem_range.mp hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,eq]
    exact odd_prime_multiples_power_bound hn hd
  have z := finite_prime_weighted_cut (Finset.range n) (fun i => 2*i+1)
    (fun _ => 1) S a (fun d => (n:ℝ)*w d) w c (by intros; norm_num)
    pr cp (fun d _ => by unfold w; positivity) step base cap P hP
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (odd_prime_discount_product H hH P p hp)
    (Nat.cast_nonneg n))
  simpa [c,w] using z
