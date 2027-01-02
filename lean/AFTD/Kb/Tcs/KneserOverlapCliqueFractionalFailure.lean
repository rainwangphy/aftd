import AFTD.Prelude

/-!
# kneser_overlap_clique_fractional_failure

Topic: combinatorics   Node: f871b1e4a2d3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

On four-sets of ten points group paths by the count in the first position and the count in the first five. A half-integral solution of the symmetric mixed inequalities, without the separate partner and zero constraints, has prefix energy 84.5 although the best majority gives 84. The statement checks the nine rows, their pair and triple inequalities and the binomial totals at twice their actual scale.
-/

open Finset in
theorem kneser_overlap_clique_fractional_failure :
    let S := ((range 2) ×ˢ (range 5)).filter fun p => p.1 ≤ p.2
    let le (p q : ℕ × ℕ) := p.1 ≤ q.1 ∧ p.2 ≤ q.2
    let f (p : ℕ × ℕ) := if p.1 = 1 then (if 2 ≤ p.2 then 2 else 1)
        else if p.2 = 4 then 1 else 0
    let g (p : ℕ × ℕ) := if p.1 = 1 ∧ 2 ≤ p.2 then 0 else if p.2 = 4 then 1 else 2
    let w (p : ℕ × ℕ) := Nat.choose 4 (p.2-p.1) * Nat.choose 5 (4-p.2)
    let M (a : ℕ) := ∑ i ∈ range 5,
      if a < i ∨ i+2 ≤ a then (2*a+1).choose i * (9-2*a).choose (4-i) else 0
    (∀ p ∈ S, 2*f p + g p ≤ 4 ∧ ∀ q ∈ S,
      (le p q → f p ≤ f q ∧ g q ≤ g p) ∧
      (p.1+q.1 ≤ 1 → p.2+q.2 ≤ 5 → ∀ u ∈ S, le p u → le q u → f p+f q ≤ f u) ∧
      (3 ≤ p.2+q.2 → ∀ v ∈ S, le v p → le v q → g p+g q+2*f v ≤ 4)) ∧
    (∑ p ∈ S, w p) = 210 ∧ (∑ p ∈ S, w p * (2*f p + g p)) = 589 ∧
    (∀ a ∈ range 4, M a ≤ 84 ∧ 2*(210+M a) < 589) := by
  intro S le f g w M
  constructor
  · have bd (p) (e : p ∈ S) : p.1 ≤ 1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 4 := by
      simp only [S,mem_filter,mem_product,mem_range] at e
      omega
    intro p ep
    have hp := bd _ ep
    constructor
    · dsimp only [f,g]
      split_ifs <;> omega
    intro q eq
    have hq := bd _ eq
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := h
      dsimp only [f,g]
      split_ifs <;> omega
    · intro h₁ h₂ u e a b
      have hu := bd _ e
      dsimp only [le] at a b
      dsimp only [f]
      split_ifs <;> omega
    · intro h v e a b
      have hv := bd _ e
      dsimp only [le] at a b
      dsimp only [f,g]
      split_ifs <;> omega
  · dsimp only [S,w,f,g,M]
    decide +kernel
