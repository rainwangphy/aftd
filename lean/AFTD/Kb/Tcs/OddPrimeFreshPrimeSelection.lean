import AFTD.Prelude

/-!
# odd_prime_fresh_prime_selection

Topic: graphs   Node: 1475e7d43761

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Let Q be a finite set of naturals. For each k in {2,4,8} suppose the number of primes r with (k+1)r < 2n ≤ 11r is at most the number of elements q of Q with kq ≤ n. Then the primes r with 3r < 2n ≤ 11r can be injected into Q, each getting q with 2q ≤ n, also 4q ≤ n if 5r < 2n, and 8q ≤ n if 9r < 2n.
-/

theorem odd_prime_fresh_prime_selection {n : ℕ} (Q : Finset ℕ)
    (counts : ∀ k ∈ ({2, 4, 8} : Finset ℕ),
      ((Finset.range (2*n)).filter fun r =>
        r.Prime ∧ (k+1)*r < 2*n ∧ 2*n ≤ 11*r).card ≤
      (Q.filter fun q => k*q ≤ n).card) :
    let T := (Finset.range (2*n)).filter fun r =>
      r.Prime ∧ 3*r < 2*n ∧ 2*n ≤ 11*r
    ∃ f : T → ℕ, Function.Injective f ∧
      ∀ r : T, f r ∈ Q ∧ 2*f r ≤ n ∧ (5*r.val < 2*n → 4*f r ≤ n) ∧
        (9*r.val < 2*n → 8*f r ≤ n) := by
  intro T
  let N (r : T) := Q.filter fun q => 2*q ≤ n ∧
    (5*r.val < 2*n → 4*q ≤ n) ∧ (9*r.val < 2*n → 8*q ≤ n)
  have hall : ∀ S : Finset T, S.card ≤ (S.biUnion N).card := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image S Subtype.val hS
    have hbound (k : ℕ) (hk : k ∈ ({2,4,8} : Finset ℕ))
        (hk' : (k+1)*r.val < 2*n)
        (hs : ∀ q, k*q ≤ n → 2*q ≤ n ∧ (5*r.val < 2*n → 4*q ≤ n) ∧
          (9*r.val < 2*n → 8*q ≤ n)) : S.card ≤ (S.biUnion N).card := by
      refine le_trans ?_ ((counts k hk).trans ?_)
      · apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
        intro s h
        obtain ⟨hmem, hpr, _, hb⟩ := Finset.mem_filter.mp s.property
        exact Finset.mem_filter.mpr ⟨hmem, hpr, lt_of_le_of_lt
          (Nat.mul_le_mul_left (k+1) (hmax s h)) hk', hb⟩
      · apply Finset.card_le_card
        intro q hq
        obtain ⟨hq, h⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hq, hs q h⟩⟩
    have h3 := (Finset.mem_filter.mp r.property).2.2.1
    by_cases h5 : 5*r.val < 2*n
    · by_cases h9 : 9*r.val < 2*n
      · exact hbound 8 (by decide) h9 (by intros; omega)
      · exact hbound 4 (by decide) h5 (by intros; omega)
    · exact hbound 2 (by decide) h3 (by intros; omega)
  obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨f, hi, fun r => Finset.mem_filter.mp (hf r)⟩
