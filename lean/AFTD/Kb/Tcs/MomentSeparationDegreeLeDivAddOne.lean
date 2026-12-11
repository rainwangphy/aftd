import AFTD.Prelude

/-!
# moment_separation_degree_le_div_add_one

Topic: combinatorics   Node: ca42d6f82709

Provenance: formalization of a published result. Source: classical consequence of Newton's identities (the power sums of exponents 1..s determine a set of s integers); the trivial bound N/d + 1 that arXiv:2612.08169 Lemma 2 improves on

Let N, d be natural numbers with 1 ≤ d ≤ N and let A, B ⊆ {0,...,N} be distinct d-separated sets. Then there is a natural number j ≤ ⌊N/d⌋ + 1 (natural-number division `N / d`) with sum_{a in A} a^j ≠ sum_{b in B} b^j. Here A and B are finite sets of natural numbers (`Finset ℕ`) contained in {0, ..., N} (`A ⊆ Finset.range (N + 1)`, same for B); a set S is d-separated when for all x, y in S with x < y we have x + d ≤ y; power sums are sums of natural numbers with 0^0 = 1, so the j = 0 sum is the cardinality.
-/

theorem in1838_newton (S : Finset ℕ) (k : ℕ) :
    (k : ℚ) * (S.val.map (Nat.cast : ℕ → ℚ)).esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * (S.val.map (Nat.cast : ℕ → ℚ)).esymm a.1 * ∑ x ∈ S, (x : ℚ) ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval (fun i : S => ((i : ℕ) : ℚ)))
    (MvPolynomial.mul_esymm_eq_sum S ℚ k)
  have he : ∀ n, MvPolynomial.aeval (fun i : S => ((i : ℕ) : ℚ)) (MvPolynomial.esymm S ℚ n) =
      (S.val.map (Nat.cast : ℕ → ℚ)).esymm n := by
    intro n
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    congr 1
    have h2 : S.val.map (Nat.cast : ℕ → ℚ) = (S.val.attach.map Subtype.val).map Nat.cast := by
      rw [Multiset.attach_map_val]
    rw [h2, Multiset.map_map]
    rfl
  have hp : ∀ n, MvPolynomial.aeval (fun i : S => ((i : ℕ) : ℚ)) (MvPolynomial.psum S ℚ n) =
      ∑ x ∈ S, (x : ℚ) ^ n := by
    intro n
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    exact Finset.sum_coe_sort S (fun x => (x : ℚ) ^ n)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, he, hp] at h
  exact h

theorem in1838_esymm_eq (A B : Finset ℕ) (s : ℕ)
    (hp : ∀ j, 1 ≤ j → j ≤ s → ∑ x ∈ A, (x : ℚ) ^ j = ∑ x ∈ B, (x : ℚ) ^ j) :
    ∀ k ≤ s, (A.val.map (Nat.cast : ℕ → ℚ)).esymm k =
      (B.val.map (Nat.cast : ℕ → ℚ)).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Multiset.esymm]
    · have hA := in1838_newton A k
      have hB := in1838_newton B k
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      apply mul_left_cancel₀ hk0
      rw [hA, hB]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), hp a.2 (by omega) (by omega)]

theorem in1838_card_le (N d : ℕ) (hd : 1 ≤ d) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (N + 1))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x < y → x + d ≤ y) : S.card ≤ N / d + 1 := by
  have hstep : ∀ x y : ℕ, x + d ≤ y → x / d + 1 ≤ y / d := by
    intro x y h
    calc x / d + 1 = (x + d) / d := (Nat.add_div_right x (by omega)).symm
      _ ≤ y / d := Nat.div_le_div_right h
  have h1 : S.card ≤ (Finset.range (N / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / d)
    · intro x hx
      have hxN := Finset.mem_range.mp (hS hx)
      have h1 : x / d ≤ N / d := Nat.div_le_div_right (by omega)
      simp
      omega
    · intro x hx y hy hxy
      simp only at hxy
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hstep x y (hs x hx y hy h)
        omega
      · have := hstep y x (hs y hy x hx h)
        omega
  simpa using h1

theorem moment_separation_degree_le_div_add_one (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N)
    (A B : Finset ℕ) (hA : A ⊆ Finset.range (N + 1)) (hB : B ⊆ Finset.range (N + 1))
    (hsA : ∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y)
    (hsB : ∀ x ∈ B, ∀ y ∈ B, x < y → x + d ≤ y) (hAB : A ≠ B) :
    ∃ j : ℕ, j ≤ N / d + 1 ∧ ∑ a ∈ A, a ^ j ≠ ∑ b ∈ B, b ^ j := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0 (Nat.zero_le _)
  simp at h0
  have hcA := in1838_card_le N d hd A hA hsA
  have hpq : ∀ j, 1 ≤ j → j ≤ A.card →
      ∑ x ∈ A, (x : ℚ) ^ j = ∑ x ∈ B, (x : ℚ) ^ j := by
    intro j _ hj
    have := hcon j (by omega)
    exact_mod_cast this
  have he := in1838_esymm_eq A B A.card hpq
  have hpoly : ((A.val.map (Nat.cast : ℕ → ℚ)).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((B.val.map (Nat.cast : ℕ → ℚ)).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    have cA : Multiset.card (A.val.map (Nat.cast : ℕ → ℚ)) = A.card := by simp
    have cB : Multiset.card (B.val.map (Nat.cast : ℕ → ℚ)) = A.card := by simp [h0]
    rw [cA, cB]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by simpa [Nat.lt_succ_iff] using hj)]
  have hroots := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have := Multiset.map_injective Nat.cast_injective hroots
  exact hAB (Finset.val_inj.mp this)
