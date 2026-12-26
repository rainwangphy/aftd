import AFTD.Prelude
import AFTD.Kb.Tcs.IsSidon

/-!
# sidon_pairs_le_differences

Topic: combinatorics   Node: 9fa429f19929

Provenance: helper lemma. arXiv:2612.41028, Proof of Theorem 1

For every natural number $N$ and every Sidon set $A$ of natural numbers such that every element $x \in A$ satisfies $1 \le x \le N$, the cardinality of $A$ satisfies $|A|(|A| - 1) \le 2(N - 1)$.
-/

/-- Every Sidon subset of {1, ..., N} satisfies |A|(|A| - 1) ≤ 2(N - 1). -/
theorem sidon_pairs_le_differences (N : ℕ) (A : Finset ℕ) (hA : IsSidon A)
    (h_bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  let f : ℕ × ℕ → Bool × ℕ := fun p =>
    if p.1 < p.2 then (false, p.2 - p.1) else (true, p.1 - p.2)
  have h_inj : Set.InjOn f (A.offDiag : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    simp only [Finset.coe_offDiag, Set.mem_offDiag] at hp hq
    rcases hp with ⟨hp1, hp2, hpne⟩
    rcases hq with ⟨hq1, hq2, hqne⟩
    dsimp [f] at heq
    split_ifs at heq with hlt1 hlt2 hlt3
    · injection heq with _ heq2
      have hsum : p.1 + q.2 = p.2 + q.1 := by omega
      have hsidon := hA p.1 hp1 q.2 hq2 p.2 hp2 q.1 hq1 hsum
      rcases hsidon with (⟨h1, _⟩ | ⟨h1, h2⟩)
      · omega
      · exact Prod.ext h1 h2.symm
    · cases heq
    · cases heq
    · injection heq with _ heq2
      have hsum : p.2 + q.1 = p.1 + q.2 := by omega
      have hsidon := hA p.2 hp2 q.1 hq1 p.1 hp1 q.2 hq2 hsum
      rcases hsidon with (⟨h1, _⟩ | ⟨h1, h2⟩)
      · omega
      · exact Prod.ext h2.symm h1
  have h_maps : Set.MapsTo f (A.offDiag : Set (ℕ × ℕ))
      ((Finset.univ ×ˢ Finset.Icc 1 (N - 1) : Finset (Bool × ℕ)) : Set (Bool × ℕ)) := by
    intro p hp
    simp only [Finset.coe_offDiag, Set.mem_offDiag] at hp
    rcases hp with ⟨h1, h2, hne⟩
    have b1 := h_bounds p.1 h1
    have b2 := h_bounds p.2 h2
    dsimp [f]
    split_ifs with hlt
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      refine ⟨by simp, ?_, ?_⟩ <;> omega
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      refine ⟨by simp, ?_, ?_⟩ <;> omega
  have h_card_le := Finset.card_le_card_of_injOn f h_maps h_inj
  have h_target : ((Finset.univ ×ˢ Finset.Icc 1 (N - 1) : Finset (Bool × ℕ)).card) = 2 * (N - 1) := by
    simp [Finset.card_product]
  have h_source : A.card * (A.card - 1) = A.offDiag.card := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  omega
