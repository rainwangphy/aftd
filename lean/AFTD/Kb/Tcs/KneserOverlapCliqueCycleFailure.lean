import AFTD.Prelude

/-!
# kneser_overlap_clique_cycle_failure

Topic: combinatorics   Node: 4ac021e93fd9

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For eleven-sets on 24 points, group by the first and last bits and by the count among the last nine positions, split at three and five. The twelve rows admit half-integral red and partner labels satisfying the two zero rules, order, lifted pair bounds and every indicated five-cycle bound. The score exceeds the majority target by at least 12467. Only the grouped relaxation is contradicted.
-/

open Finset in
theorem kneser_overlap_clique_cycle_failure :
    let S := range 2 ×ˢ range 3 ×ˢ range 2
    let le (p q : ℕ × ℕ × ℕ) := p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ q.2.2 ≤ p.2.2
    let red (p q : ℕ × ℕ × ℕ) := p.1+q.1 ≤ 1 ∧ 2 ≤ p.2.1+q.2.1
    let blue (p q : ℕ × ℕ × ℕ) := p.2.2+q.2.2 ≤ 1 ∧ p.2.1+q.2.1 ≤ 3
    let f (p : ℕ × ℕ × ℕ) := if p.1 = 1 then (if p.2.1 = 2 then 1 else 2)
      else if p.2.1 = 0 then 1 else 0
    let x (p : ℕ × ℕ × ℕ) := if p.2.1 = 2 ∨ p = (0,1,1) then 1 else 0
    let z (p : ℕ × ℕ × ℕ) := if p.1 = 1 then (if p.2.1 = 2 then 1 else 0)
      else if p.2 = (2,1) then 2 else 1
    let D := (range 2 ×ˢ range 10 ×ˢ range 2).filter fun p => p.2.2 ≤ p.2.1
    let w (p : ℕ × ℕ × ℕ) := Nat.choose 8 (p.2.1-p.2.2) * Nat.choose 14 (11-p.1-p.2.1)
    let row (p : ℕ × ℕ × ℕ) := (p.1, (if p.2.1 ≤ 2 then 0 else if p.2.1 ≤ 4 then 1 else 2), p.2.2)
    let M (a : ℕ) := ∑ i ∈ range 12,
      if a < i ∨ i+2 ≤ a then (2*a+1).choose i * (23-2*a).choose (11-i) else 0
    (∀ p ∈ S, x p ≤ z p ∧ f p + z p ≤ 2 ∧
      (p.2.2 = 0 → p.2.1 < 2 → x p = 0) ∧ (p.1 = 0 → 0 < p.2.1 → f p = 0) ∧
      ∀ q ∈ S, (le p q → f p ≤ f q ∧ x q ≤ x p ∧ z q ≤ z p) ∧
        (red p q → ∀ u ∈ S, le p u → le q u → f p + f q ≤ f u) ∧
        (blue p q → (∀ v ∈ S, le v p → le v q → x p + z q + f v ≤ 2) ∧
          ∀ c ∈ S, red p c → red q c → f p + f q + f c + x p + z q ≤ 4)) ∧
    (∑ p ∈ D, w p) = 2496144 ∧
    (∑ p ∈ D, w p * (2*f (row p) + x (row p) + z (row p))) = 7306810 ∧
    (∀ a ∈ range 11, M a ≤ 1144794 ∧ 2*(2496144 + M a + 12467) ≤ 7306810) := by
  intro S le red blue f x z D w row M
  constructor
  · have bound : ∀ p ∈ S, x p ≤ z p ∧ f p + z p ≤ 2 ∧
        (p.2.2 = 0 → p.2.1 < 2 → x p = 0) ∧ (p.1 = 0 → 0 < p.2.1 → f p = 0) := by
      dsimp only [S,f,x,z]
      decide +kernel
    have order : ∀ p ∈ S, ∀ q ∈ S, le p q → f p ≤ f q ∧ x q ≤ x p ∧ z q ≤ z p := by
      dsimp only [S,le,f,x,z]
      decide +kernel
    have high : ∀ p ∈ S, ∀ q ∈ S, red p q → ∀ u ∈ S, le p u → le q u → f p + f q ≤ f u := by
      dsimp only [S,le,red,f]
      decide +kernel
    have low : ∀ p ∈ S, ∀ q ∈ S, blue p q → ∀ v ∈ S, le v p → le v q → x p + z q + f v ≤ 2 := by
      dsimp only [S,le,blue,f,x,z]
      decide +kernel
    have cyc : ∀ p ∈ S, ∀ q ∈ S, blue p q →
        ∀ c ∈ S, red p c → red q c → f p + f q + f c + x p + z q ≤ 4 := by
      dsimp only [S,red,blue,f,x,z]
      decide +kernel
    intro p hp
    obtain ⟨a,b,c,d⟩ := bound p hp
    refine ⟨a,b,c,d,?_⟩
    intro q hq
    exact ⟨order p hp q hq,high p hp q hq,fun h => ⟨low p hp q hq h,cyc p hp q hq h⟩⟩
  · dsimp only [D,w,row,f,x,z,M]
    decide +kernel
