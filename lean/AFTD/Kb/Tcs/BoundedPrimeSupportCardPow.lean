import AFTD.Prelude

/-!
# bounded_prime_support_card_pow

Topic: graphs   Node: 8e74337afdb2

Provenance: helper lemma. Counting the repeated requests in divisor_matching_prime_reserve for the general transfer in OP-4714. A single assigned support has only as many preimages as integers with prime divisors in an associated bounded set.

If all elements of a finite set S are positive naturals at most N with prime divisors contained in P, then for any positive integer k its cardinality to the kth power is at most N times the kth power of k raised to the size of P.
-/

theorem bounded_prime_support_card_pow (S P : Finset ℕ) {N k : ℕ} (hk : 0 < k)
    (hs : ∀ x ∈ S, 0 < x ∧ x ≤ N ∧ x.primeFactors ⊆ P) :
    S.card ^ k ≤ N * (k ^ P.card) ^ k := by
  classical
  let q (x : ℕ) := ∏ p ∈ P, p ^ (x.factorization p / k)
  let r (x : ℕ) := ∏ p ∈ P, p ^ (x.factorization p % k)
  have enc (x : ℕ) (hx : x ∈ S) : x = q x ^ k * r x := by
    obtain ⟨hpos, _, hsub⟩ := hs x hx
    calc
      x = ∏ p ∈ x.primeFactors, p ^ x.factorization p :=
        Nat.prod_primeFactors_pow_factorization hpos.ne'
      _ = ∏ p ∈ P, p ^ x.factorization p := by
        apply Finset.prod_subset hsub
        intro p _ hp
        have hz : x.factorization p = 0 := by
          by_contra hne
          exact hp (Finsupp.mem_support_iff.mpr hne)
        rw [hz, pow_zero]
      _ = q x ^ k * r x := by
        dsimp only [q,r]
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro p _
        rw [← pow_mul, ← pow_add, Nat.mul_comm (x.factorization p / k), Nat.add_comm (k * _), Nat.mod_add_div]
  have hq (x : ℕ) (hx : x ∈ S) : 0 < q x ∧ q x ^ k ≤ N := by
    have hpos := (hs x hx).1
    have hle := (hs x hx).2.1
    constructor
    · by_contra! hqe
      rw [enc x hx, Nat.eq_zero_of_le_zero hqe, zero_pow hk.ne', zero_mul] at hpos
      omega
    · have hd : q x ^ k ∣ x := ⟨r x, enc x hx⟩
      exact (Nat.le_of_dvd hpos hd).trans hle
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he, zero_pow hk.ne']
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S q hn
  let code : S → Fin (q m) × (P → Fin k) := fun x =>
    (⟨q x.val - 1, by
      have := (hq x.val x.property).1
      have := hmax x.val x.property
      omega⟩, fun p => ⟨x.val.factorization p.val % k, Nat.mod_lt _ hk⟩)
  have hi : Function.Injective code := by
    intro x y heq
    have hfst : q x.val - 1 = q y.val - 1 :=
      congrArg (fun z => z.1.val) heq
    have hqxy : q x.val = q y.val := by
      have := (hq x.val x.property).1
      have := (hq y.val y.property).1
      omega
    have hrxy : r x.val = r y.val := by
      apply Finset.prod_congr rfl
      intro p hp
      have hmod : x.val.factorization p % k = y.val.factorization p % k :=
        congrArg (fun z => (z.2 ⟨p,hp⟩).val) heq
      rw [hmod]
    apply Subtype.ext
    exact (enc x.val x.property).trans
      (by rw [hqxy, hrxy]; exact (enc y.val y.property).symm)
  have hcard := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  refine (Nat.pow_le_pow_left hcard k).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (hq m hm).2
