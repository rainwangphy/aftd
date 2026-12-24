import AFTD.Prelude

/-!
# cake_table_terminal

Topic: fair_division   Node: 1cf9aef9a5b8

Provenance: helper lemma. OP-4191, IN-2663, session 6 of bounded_envy_free_two_intervals. Source goal at https://www.cs.toronto.edu/~nisarg/publication.html under Cake Cutting. Compare arXiv:2405.14068 for verification of fixed programs. The finite rational construction extends the back-and-forth argument of cake_two_intervals_ordered_field_criterion to synthesis at a fixed query budget.

Given the past scalar list s and the constraints P of a transcript, a leaf chooses at most n*c cells with real endpoints in the specified alphabet. Every monotone normalized table of cumulative values at those endpoints and the entries of s satisfying P, with values in the last alphabet, must certify the partition, capacity and envy comparisons.
-/

def cake_table_terminal {n : ℕ} (c : ℕ) (G : ℕ → Set ℝ) (s : List ℝ)
    (P : (Fin n → ℝ → ℝ) → Prop) : Prop :=
  ∃ k : ℕ, k ≤ n*c ∧ ∃ (t : ℕ → ℝ) (o : Fin k → Fin n),
    (∀ j ≤ k, t j ∈ G (s.length+n*c+1)) ∧
    let L := ((List.range (k+1)).map t) ++ s
    ∀ F : Fin n → ℝ → ℝ, (∀ i, F i 0 = 0 ∧ F i 1 = 1 ∧
      (∀ x ∈ L, F i x ∈ G ((s.length+n*c+1)*(n+1)) ∧ 0 ≤ F i x ∧ F i x ≤ 1) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≤ y → F i x ≤ F i y)) →
      P F → t 0 = 0 ∧ t k = 1 ∧ (∀ j < k, t j ≤ t (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j = i).card ≤ c) ∧
      ∀ i j, (∑ l : Fin k, if o l = j then max 0 (F i (t (l.val+1))-F i (t l.val)) else 0) ≤
        ∑ l : Fin k, if o l = i then max 0 (F i (t (l.val+1))-F i (t l.val)) else 0
