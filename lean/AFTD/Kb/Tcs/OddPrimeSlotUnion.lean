import AFTD.Prelude

/-!
# odd_prime_slot_union

Topic: graphs   Node: 1709c0ef751d

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For a finite set P of primes put σ = ∑ 1/p. Then n(σ−σ²/2) is at most the number of integers in [1,n] divisible by a prime in P plus the cardinality of P.
-/

theorem odd_prime_slot_union (n : ℕ) (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    let σ := ∑ p ∈ P, 1/(p:ℝ)
    n * (σ - σ^2 / 2) ≤
      (((Finset.range n).filter fun i => ∃ p ∈ P, p ∣ i+1).card : ℝ) + P.card := by
  let M := fun p : ℕ => (Finset.range n).filter fun i => p ∣ i+1
  have goal (T : Finset ℕ) (sub : T ⊆ P) :
      n * ((∑ p ∈ T, 1/(p:ℝ)) - (∑ p ∈ T, 1/(p:ℝ))^2 / 2) ≤
        ((T.biUnion M).card : ℝ) + T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      have ht : T ⊆ P := fun _ hx => sub (Finset.mem_insert_of_mem hx)
      have pp := pr p (sub (Finset.mem_insert_self _ _))
      have overlap : M p ∩ T.biUnion M ⊆ T.biUnion (fun q => M (p*q)) := by
        intro i hi
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
        obtain ⟨q,hq,hb⟩ := Finset.mem_biUnion.mp b
        have cop := (Nat.coprime_primes pp (pr q (ht hq))).mpr
          (by rintro rfl; contradiction)
        obtain ⟨hr,dv⟩ := Finset.mem_filter.mp a
        exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr
          ⟨hr,cop.mul_dvd_of_dvd_of_dvd dv (Finset.mem_filter.mp hb).2⟩⟩
      have upper : ((M p ∩ T.biUnion M).card : ℝ) ≤
          (n:ℝ)/p * (∑ q ∈ T, 1/(q:ℝ)) := by
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ q ∈ T, ((M (p*q)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card overlap).trans Finset.card_biUnion_le
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro q hq
            dsimp only [M]
            rw [Nat.card_multiples,div_mul_div_comm,mul_one,← Nat.cast_mul]
            exact Nat.cast_div_le
      have lower : (n:ℝ)/p ≤ ((M p).card : ℝ) + 1 := by
        rw [show (M p).card = n/p from Nat.card_multiples _ _]
        apply (div_le_iff₀ (by exact_mod_cast pp.pos : (0:ℝ) < p)).mpr
        rw [mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ n pp.pos).le
      have union : ((M p ∪ T.biUnion M).card : ℝ) + ↑(M p ∩ T.biUnion M).card =
          ↑(M p).card + ↑(T.biUnion M).card := by
        exact_mod_cast Finset.card_union_add_card_inter (M p) (T.biUnion M)
      have extra : 0 ≤ (n:ℝ) * (1/(p:ℝ))^2 := by positivity
      rw [Finset.sum_insert hp,Finset.biUnion_insert,Finset.card_insert_of_notMem hp,
        Nat.cast_add,Nat.cast_one]
      rw [← mul_one_div (n:ℝ) (p:ℝ)] at upper lower
      linarith only [ih ht,upper,lower,union,extra]
  have conv : ((Finset.range n).filter fun i => ∃ p ∈ P, p ∣ i+1) = P.biUnion M := by
    ext i
    simp only [M,Finset.mem_filter,Finset.mem_biUnion]
    grind
  intro σ
  rw [conv]
  exact goal P (Finset.Subset.refl P)
