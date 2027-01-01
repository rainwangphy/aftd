import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeBandReciprocals
import AFTD.Kb.Tcs.OddPrimeSlotUnion
import AFTD.Kb.Tcs.OddPrimeBandLabels

/-!
# odd_prime_band_singletons

Topic: graphs   Node: 48121131a875

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

Suppose n ≥ 20000 and log(2n) ≥ 30000. Let a assign a finite set S of odd primes r with r² < 2n to primes p ≤ r with 2p² ≤ n. Require the sum of r^(log(2)/log(2n)−1) in each group to be at most 1/p. For any subset P of the image with p⁵ ≥ (2n)² throughout, the number of positive odd labels below 2n divisible by a source assigned into P is at most the number of inputs in [1,n] divisible by a prime in P.
-/

theorem odd_prime_band_singletons {n : ℕ} (hn : 20000 ≤ n) (hl : 30000 ≤ Real.log (2*(n:ℝ)))
    (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ r*r < 2*n ∧ (a r).Prime ∧ 2*(a r)*(a r) ≤ n ∧ a r ≤ r)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r=p),
      (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ 1/(p:ℝ))
    (P : Finset ℕ) (sub : P ⊆ S.image a) (band : ∀ p ∈ P, (2*n)^2 ≤ p^5) :
    ((Finset.range n).filter (fun i => ∃ r ∈ S, a r ∈ P ∧ r ∣ 2*i+1)).card ≤
      ((Finset.range n).filter (fun i => ∃ p ∈ P, p ∣ i+1)).card := by
  have target (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2*p*p ≤ n := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (sub hp)
    exact ⟨(pr r hr).2.2.2.1,(pr r hr).2.2.2.2.1⟩
  let σ := ∑ p ∈ P, 1/(p:ℝ)
  have lo : 0 ≤ σ := by unfold σ; positivity
  have hi : σ ≤ 1/3 := odd_prime_band_reciprocals hl P target band
  have cost : (P.card:ℝ) ≤ (n:ℝ)/100 * σ := by
    unfold σ
    rw [Finset.mul_sum]
    calc
      _ = ∑ _p ∈ P, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨pp,sq⟩ := target p hp
        rw [mul_one_div,le_div_iff₀ (by exact_mod_cast pp.pos : (0:ℝ)<p)]
        have hn' : (20000:ℝ) ≤ n := by exact_mod_cast hn
        have sq' : (2:ℝ)*p*p ≤ n := by exact_mod_cast sq
        linarith only [hn',sq',sq_nonneg ((p:ℝ)-50)]
  have slots := odd_prime_slot_union n P (fun p h => (target p h).1)
  dsimp only at slots
  have gain : 0 ≤ σ * (1/3-σ) := mul_nonneg lo (sub_nonneg.mpr hi)
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (odd_prime_band_labels hn S a pr cap P sub band).trans ?_
  linarith only [cost,slots,mul_nonneg (Nat.cast_nonneg n) gain,
    mul_nonneg (Nat.cast_nonneg n) lo]
