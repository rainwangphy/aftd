import AFTD.Prelude

/-!
# odd_prime_sieve_recurrence

Topic: graphs   Node: e86d9fde9eac

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For naturals n,k and real L, write E(d,T) for L times the difference between d times the count of 0 ≤ i < n with d dividing ki+1 and no q in T dividing ki+1, and n times the product over T of 1−1/q. For positive p outside T and coprime to d, E(d,T∪{p})=E(d,T)−E(dp,T)/p.
-/

open Finset in
theorem odd_prime_sieve_recurrence (n k : ℕ) (L : ℝ) :
    let E := fun (d : ℕ) (T : Finset ℕ) =>
      ((d:ℝ)*(((range n).filter fun i => d ∣ k*i+1 ∧ ∀ q ∈ T, ¬ q ∣ k*i+1).card:ℝ)
        - n*(∏ q ∈ T, (1-1/(q:ℝ)))) * L
    ∀ T : Finset ℕ, ∀ p : ℕ, 0 < p → p ∉ T → ∀ d : ℕ, d.Coprime p →
      E d (insert p T) = E d T - E (d*p) T / p := by
  intro E T p hp hpt d dp
  let I := fun (d : ℕ) (T : Finset ℕ) =>
    (range n).filter fun i => d ∣ k*i+1 ∧ ∀ q ∈ T, ¬ q ∣ k*i+1
  have eq₁ : (I d T).filter (fun i => p ∣ k*i+1) = I (d*p) T := by
    ext i
    simp only [I,mem_filter]
    exact ⟨fun h => ⟨h.1.1,dp.mul_dvd_of_dvd_of_dvd h.1.2.1 h.2,h.1.2.2⟩,
      fun h => ⟨⟨h.1,(dvd_mul_right _ _).trans h.2.1,h.2.2⟩,(dvd_mul_left _ _).trans h.2.1⟩⟩
  have eq₂ : (I d T).filter (fun i => ¬ p ∣ k*i+1) = I d (insert p T) := by
    ext i
    simp only [I,mem_filter,forall_mem_insert]
    tauto
  have count := card_filter_add_card_filter_not (s:=I d T) (fun i => p ∣ k*i+1)
  rw [eq₁,eq₂] at count
  have tot : ((I d T).card:ℝ) = (I (d*p) T).card + ((I d (insert p T)).card:ℝ) := by
    exact_mod_cast count.symm
  unfold E
  unfold I at tot
  rw [tot,prod_insert hpt,Nat.cast_mul]
  have pos : (0:ℝ) < p := by exact_mod_cast hp
  field_simp
  ring
