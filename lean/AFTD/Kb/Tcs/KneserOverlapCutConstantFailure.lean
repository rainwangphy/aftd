import AFTD.Prelude

/-!
# kneser_overlap_cut_constant_failure

Topic: combinatorics   Node: 61b078e4794f

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For k=9,s=2, red and cut exclusive sizes 10 and 7, and three shared points, take red cutoffs (7,7,6,6) by shared rank and cut threshold four. The cost is 100716. After either endpoint transfer using either uniform red decision, every antitone chain of new cut thresholds costs at least 100884 with the row multiplicities included. A nonconstant red decision achieves 97944.
-/

open Finset in
theorem kneser_overlap_cut_constant_failure :
    let D (p q h i a b j : ℕ) := if i+j ≤ 9 then
      let r := 9-(i+j)
      (h.choose i)*(q.choose j)*((if r < a then (p-1).choose r else 0) +
        (if 1 ≤ r ∧ r+b ≤ p then (p-1).choose (r-1) else 0)) else 0
    let row (p q h i a b t : ℕ) := ∑ j ∈ range (q+1),
      if j < t then D p q h i a b j else D p q h (h-i) b a (q-j)
    let f (i : ℕ) := if i ≤ 1 then 7 else 6
    let old := ∑ i ∈ range 4, row 10 7 3 i (f i) (f (3-i)) 4
    let cost (p q a b c x y z : ℕ) :=
      row p q 2 0 a c x + row p q 2 1 b b y + row p q 2 2 c a z
    old = 100716 ∧
    (∀ x y z : ℕ, z ≤ y → y ≤ x → x ≤ 9 →
      100884 ≤ cost 10 8 7 7 6 x y z ∧ 100884 ≤ cost 10 8 7 6 6 x y z) ∧
    (∀ x y z : ℕ, z ≤ y → y ≤ x → x ≤ 8 →
      100884 ≤ cost 11 7 7 7 6 x y z ∧ 100884 ≤ cost 11 7 8 7 7 x y z) ∧
    cost 11 7 8 7 6 4 4 4 = 97944 := by
  intro D row f old cost
  refine ⟨?_,?_,?_,?_⟩
  · unfold old f row D
    decide +kernel
  · have aux : ∀ t ∈ range 10,
        (if t ≤ 3 then 21504 else if t ≤ 5 then 23688 else 28644) ≤ row 10 8 2 0 7 6 t ∧
        (if t ≤ 3 then 28644 else if t ≤ 5 then 23688 else 21504) ≤ row 10 8 2 2 6 7 t ∧
        (if 4 ≤ t ∧ t ≤ 5 then 55272 else 52416) ≤ row 10 8 2 1 7 7 t ∧
        56952 ≤ row 10 8 2 1 6 6 t := by
      unfold row D
      decide +kernel
    intro x y z h1 h2 h3
    have u := (aux x (mem_range.mpr (by omega))).1
    have v := (aux y (mem_range.mpr (by omega))).2.2
    have w := (aux z (mem_range.mpr (by omega))).2.1
    unfold cost
    split_ifs at u v w <;> constructor <;> omega
  · have aux : ∀ t ∈ range 9,
        (if t ≤ 3 then 22617 else if t = 4 then 24192 else 28812) ≤ row 11 7 2 0 7 6 t ∧
        (if t ≤ 3 then 28812 else if t = 4 then 24192 else 22617) ≤ row 11 7 2 2 6 7 t ∧
        (if t ≤ 3 then 21042 else if t = 4 then 23982 else 25452) ≤ row 11 7 2 0 8 7 t ∧
        (if t ≤ 3 then 25452 else if t = 4 then 23982 else 21042) ≤ row 11 7 2 2 7 8 t ∧
        (if t = 4 then 52920 else 56490) ≤ row 11 7 2 1 7 7 t := by
      unfold row D
      decide +kernel
    intro x y z h1 h2 h3
    have a := aux x (mem_range.mpr (by omega))
    have b := (aux y (mem_range.mpr (by omega))).2.2.2.2
    have c := aux z (mem_range.mpr (by omega))
    obtain ⟨u,_,w,_⟩ := a
    obtain ⟨_,v,_,r,_⟩ := c
    unfold cost
    split_ifs at u v w r b <;> constructor <;> omega
  · unfold cost row D
    decide +kernel
