import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDiscountGroupsEventually
import AFTD.Kb.Tcs.OddPrimeSieveSparse
import AFTD.Kb.Tcs.OddPrimeSingletonsOfSieve

/-!
# odd_prime_sparse_singletons

Topic: graphs   Node: de4e9be7ad72

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Theorem 26 gives finite orders. This uniform inequality handles sparse unions in the square-root prime assignment.

For all sufficiently large natural n there is an assignment a of the odd primes r with r² < 2n to primes p with 2p² ≤ n such that for every subset P of the image with sum of reciprocals at most 1/6, the number of odd positive integers below 2n divisible by at least one such r with a(r) in P is at most the number of positive integers at most n divisible by at least one prime in P.
-/

theorem odd_prime_sparse_singletons :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      ∃ a : ℕ → ℕ, (∀ r ∈ S, (a r).Prime ∧ 2*(a r)*(a r) ≤ n) ∧
        ∀ P : Finset ℕ, P ⊆ S.image a → (∑ p ∈ P, 1/(p:ℝ)) ≤ 1/6 →
          ((Finset.range n).filter (fun i => ∃ r ∈ S, a r ∈ P ∧ r ∣ 2*i+1)).card ≤
            ((Finset.range n).filter (fun i => ∃ p ∈ P, p ∣ i+1)).card := by
  obtain ⟨H,K,_,M,hM⟩ := odd_prime_discount_groups_eventually
  obtain ⟨J,hJ⟩ := odd_prime_sieve_sparse
  refine ⟨max M J,?_⟩
  intro n hn S
  obtain ⟨a,ha,cap,rcap,_⟩ := hM n (by omega)
  have bound (p : ℕ) : (1 - 1/max (H:ℝ) (p:ℝ))/p ≤ 1/(p:ℝ) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
  have pr (r : ℕ) (hr : r ∈ S) :
      r.Prime ∧ 2 < r ∧ r*r < 2*n ∧ (a r).Prime ∧ 2*(a r)*(a r) ≤ n ∧ a r ≤ r :=
    ⟨(Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.1,
     (Finset.mem_filter.mp hr).2.2.2, (ha _ hr).1, (ha _ hr).2.1, (ha _ hr).2.2.le⟩
  refine ⟨a,fun r hr => ⟨(ha _ hr).1,(ha _ hr).2.1⟩,?_⟩
  intro P hp sm
  let R := S.filter fun r => a r ∈ P
  have pp (p : ℕ) (h : p ∈ P) : p.Prime ∧ Nat.Coprime 1 p ∧ p*p < 2*n := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (hp h)
    have le := (ha r hr).2.2.le
    exact ⟨(ha r hr).1,by simp,(Nat.mul_le_mul le le).trans_lt (pr r hr).2.2.1⟩
  have rp (r : ℕ) (h : r ∈ R) : r.Prime ∧ Nat.Coprime 2 r ∧ r*r < 2*n := by
    obtain ⟨prime,odd,sq,_⟩ := pr _ (Finset.mem_filter.mp h).1
    exact ⟨prime,(Nat.coprime_primes Nat.prime_two prime).mpr odd.ne,sq⟩
  have rs : (∑ r ∈ R, 1/(r:ℝ)) ≤ 1/6 := by
    have mapR : ∀ r ∈ R, a r ∈ P := fun _ h => (Finset.mem_filter.mp h).2
    rw [← Finset.sum_fiberwise_of_maps_to mapR (fun r : ℕ => 1/(r:ℝ))]
    refine le_trans (Finset.sum_le_sum ?_) sm
    intro p h
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (show R ⊆ S from Finset.filter_subset _ _)) (by intros; positivity))
      ((rcap p (hp h)).trans (bound p))
  apply odd_prime_singletons_of_sieve S a pr (fun p h => (cap p h).trans (bound p)) P hp
  · simpa only [one_mul] using (hJ n (by omega) 1 le_rfl (by decide) P pp sm).2
  exact (hJ n (by omega) 2 (by decide) le_rfl R rp rs).1
