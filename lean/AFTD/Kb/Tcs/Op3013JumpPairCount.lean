import AFTD.Prelude

/-!
# op_3013_jump_pair_count

Topic: automata   Node: 1cae923f3458

Provenance: helper lemma. Counting lemma for OP-3013. Delay choices in the progression construction.

For natural numbers n and H there is a finite set of at most 2n times (floor log base two of n plus one) pairs that includes every positive delay δ less than H paired with any nonnegative k satisfying (k+1)δ ≤ n. The base-two logarithm on naturals takes value zero at n=0.
-/

theorem op_3013_jump_pair_count (n H : ℕ) :
    ∃ P : Finset (ℕ × ℕ), P.card ≤ 2*n*(Nat.log 2 n + 1) ∧
      ∀ δ k : ℕ, 0 < δ → δ < H → (k+1)*δ ≤ n → (δ,k) ∈ P := by
  let B := Finset.range (Nat.log 2 n + 1)
  let A : ℕ → Finset (ℕ × ℕ) := fun b =>
    Finset.range (2^(b+1)) ×ˢ Finset.range (n / 2^b)
  refine ⟨B.biUnion A, ?_, ?_⟩
  · have bound : ∀ b ∈ B, (A b).card ≤ 2*n := by
      intro b _
      simp only [A, Finset.card_product, Finset.card_range]
      rw [pow_succ', Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_div_le n (2^b))
    calc
      (B.biUnion A).card ≤ B.card * (2*n) :=
        Finset.card_biUnion_le_card_mul B A (2*n) bound
      _ = 2*n*(Nat.log 2 n + 1) := by
        have hb : B.card = Nat.log 2 n + 1 := Finset.card_range _
        rw [hb, Nat.mul_comm]
  · intro δ k hδ _ h
    have hdn : δ ≤ n := by
      rw [Nat.succ_mul] at h
      omega
    have hb : Nat.log 2 δ ∈ B :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hdn))
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 δ, hb, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two δ)
    · have hp : 0 < 2 ^ Nat.log 2 δ := by positivity
      apply Finset.mem_range.mpr
      exact (Nat.le_div_iff_mul_le hp).mpr
        ((Nat.mul_le_mul_left (k+1) (Nat.pow_log_le_self 2 hδ.ne')).trans h)
