import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeBandMultiple

/-!
# odd_prime_band_labels

Topic: graphs   Node: 2897d42d3852

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For n ≥ 20000, suppose a sends a finite set S of odd primes r with r² < 2n to primes p ≤ r with 2p² ≤ n, the sum of r^(log(2)/log(2n)−1) in each group being at most 1/p. For any subset P of the image with p⁵ ≥ (2n)², the number of positive odd labels below 2n divisible by a source r in S with a(r) in P is at most (4/5)n times the sum of reciprocals of P.
-/

theorem odd_prime_band_labels {n : ℕ} (hn : 20000 ≤ n)
    (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ r*r < 2*n ∧ (a r).Prime ∧ 2*(a r)*(a r) ≤ n ∧ a r ≤ r)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r=p),
      (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ 1/(p:ℝ))
    (P : Finset ℕ) (sub : P ⊆ S.image a) (band : ∀ p ∈ P, (2*n)^2 ≤ p^5) :
    (((Finset.range n).filter (fun i => ∃ r ∈ S, a r ∈ P ∧ r ∣ 2*i+1)).card : ℝ) ≤
      (4/5:ℝ)*n*∑ p ∈ P, 1/(p:ℝ) := by
  let A := fun r : ℕ => (Finset.range n).filter fun i => r ∣ 2*i+1
  let G := fun p => S.filter (fun r => a r=p)
  let B := fun p => (G p).biUnion A
  let c := (4/5:ℝ)*n
  let s := Real.log 2 / Real.log (2*(n:ℝ)) - 1
  have row (p : ℕ) (hp : p ∈ P) : ((B p).card:ℝ) ≤ c*(1/(p:ℝ)) := by
    calc
      _ ≤ ∑ r ∈ G p, ((A r).card:ℝ) := by
        exact_mod_cast (show (B p).card ≤ ∑ r ∈ G p, (A r).card from Finset.card_biUnion_le)
      _ ≤ ∑ r ∈ G p, c*(r:ℝ)^s := by
        refine Finset.sum_le_sum fun r h => ?_
        obtain ⟨hr,eq⟩ := Finset.mem_filter.mp h
        obtain ⟨prime,_,small,_,_,le⟩ := pr r hr
        have hpr : p ≤ r := eq ▸ le
        exact odd_prime_band_multiple hn prime.pos small
          ((band _ hp).trans (Nat.pow_le_pow_left hpr 5))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cap _ (sub hp)) (by unfold c; positivity)
  have cover : ((Finset.range n).filter (fun i => ∃ r ∈ S, a r ∈ P ∧ r ∣ 2*i+1)) ⊆
      P.biUnion B := by
    intro i hi
    obtain ⟨hi,r,hr,hp,hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨a r,hp,Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩,Finset.mem_filter.mpr ⟨hi,hd⟩⟩⟩
  calc
    _ ≤ ∑ p ∈ P, ((B p).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, c*(1/(p:ℝ)) := Finset.sum_le_sum row
    _ = _ := by rw [← Finset.mul_sum]
