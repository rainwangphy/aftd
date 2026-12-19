import AFTD.Prelude
import AFTD.Kb.Tcs.PairCoveringNumber

/-!
# pair_covering_number_quadratic_line_ge

Topic: combinatorics   Node: f31ed8c57e1c

Provenance: helper lemma. arXiv:2612.28217 Infinitely many drops in the mediation number, Proposition 2.4

For every integer q ≥ 2, letting n = q(q + 1), the pair covering number satisfies C(n, q + 1, 2) ≥ n.
-/

/-- Lower bound on the pair covering number on the quadratic line n = q(q + 1). -/
theorem pair_covering_number_quadratic_line_ge (q : ℕ) (hq : 2 ≤ q) :
    q * (q + 1) ≤ pair_covering_number (q * (q + 1)) (q + 1) := by
  open Finset in
  let n := q * (q + 1)
  have hk_le_n : q + 1 ≤ n := by
    dsimp [n]
    have : 1 ≤ q := by omega
    calc q + 1 = 1 * (q + 1) := by ring
    _ ≤ q * (q + 1) := Nat.mul_le_mul_right (q + 1) this
  have h_nonempty : { b : ℕ | ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = q + 1) ∧
      (∀ u v : Fin n, u ≠ v → ∃ block ∈ B, u ∈ block ∧ v ∈ block) ∧ B.card = b }.Nonempty := by
    let B := powersetCard (q + 1) (univ : Finset (Fin n))
    refine ⟨B.card, B, ?_, ?_, rfl⟩
    · intro s hs
      rw [mem_powersetCard] at hs
      exact hs.2
    · intro u v huv
      have hpair_card : ({u, v} : Finset (Fin n)).card = 2 := card_pair huv
      have hsub : ({u, v} : Finset (Fin n)) ⊆ univ := subset_univ _
      have huniv_card : (univ : Finset (Fin n)).card = n := by simp
      have h2k : ({u, v} : Finset (Fin n)).card ≤ q + 1 := by rw [hpair_card]; omega
      have hkn' : q + 1 ≤ (univ : Finset (Fin n)).card := by rw [huniv_card]; exact hk_le_n
      obtain ⟨block, hsub_b, hbu, hcard⟩ := exists_subsuperset_card_eq hsub h2k hkn'
      refine ⟨block, ?_, ?_, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨hbu, hcard⟩
      · apply hsub_b
        simp
      · apply hsub_b
        simp
  have h_bound : ∀ b ∈ { b : ℕ | ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = q + 1) ∧
      (∀ u v : Fin n, u ≠ v → ∃ block ∈ B, u ∈ block ∧ v ∈ block) ∧ B.card = b }, n ≤ b := by
    rintro b ⟨B, hB, hcov, rfl⟩
    have h_deg : ∀ x : Fin n, q + 1 ≤ (B.filter (x ∈ ·)).card := by
      intro x
      have hsub : univ \ {x} ⊆ (B.filter (x ∈ ·)).biUnion (fun s => s \ {x}) := by
        intro y hy
        rw [mem_sdiff, mem_singleton] at hy
        obtain ⟨s, hsB, hx, hy'⟩ := hcov x y (Ne.symm hy.2)
        rw [mem_biUnion]
        refine ⟨s, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨hsB, hx⟩
        · rw [mem_sdiff, mem_singleton]
          exact ⟨hy', hy.2⟩
      have hcard_sdiff : (univ \ {x} : Finset (Fin n)).card = n - 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_univ x))]
        simp
      have hcard_mul : #((B.filter (x ∈ ·)).biUnion (fun s => s \ {x})) ≤ #(B.filter (x ∈ ·)) * q := by
        apply card_biUnion_le_card_mul
        intro s hs
        rw [mem_filter] at hs
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hs.2), hB s hs.1, card_singleton]
        omega
      have h1 := card_le_card hsub
      have h_bx_q : n - 1 ≤ (B.filter (x ∈ ·)).card * q := by omega
      by_contra hlt
      have hle : (B.filter (x ∈ ·)).card ≤ q := by omega
      have hmul : (B.filter (x ∈ ·)).card * q ≤ q * q := Nat.mul_le_mul_right q hle
      have hlt2 : q * q < n - 1 := by
        dsimp [n]
        have : q * (q + 1) = q * q + q := by ring
        omega
      omega
    have h_sum_deg : ∑ x : Fin n, (q + 1) ≤ ∑ x : Fin n, (B.filter (x ∈ ·)).card := by
      apply sum_le_sum
      intro x _
      exact h_deg x
    have h_lhs : ∑ x : Fin n, (q + 1) = n * (q + 1) := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h_rhs : ∑ x : Fin n, (B.filter (x ∈ ·)).card = B.card * (q + 1) := by
      have h1 : ∀ x : Fin n, #(B.filter (x ∈ ·)) = ∑ s ∈ B, if x ∈ s then 1 else 0 := by
        intro x
        rw [card_eq_sum_ones, sum_filter]
      have h2 : ∀ s ∈ B, #s = ∑ x : Fin n, if x ∈ s then 1 else 0 := by
        intro s _
        rw [card_eq_sum_ones, ← sum_filter]
        congr 1
        ext x
        simp
      have h_double : ∑ x : Fin n, #(B.filter (x ∈ ·)) = ∑ s ∈ B, #s := by
        simp_rw [h1]
        rw [sum_comm]
        apply sum_congr rfl
        intro s hs
        rw [h2 s hs]
      rw [h_double]
      have h_cards : ∀ s ∈ B, #s = q + 1 := hB
      rw [sum_congr rfl h_cards, sum_const, smul_eq_mul]
    rw [h_lhs, h_rhs] at h_sum_deg
    exact Nat.le_of_mul_le_mul_right h_sum_deg (by omega)
  dsimp [pair_covering_number]
  exact le_csInf h_nonempty h_bound
