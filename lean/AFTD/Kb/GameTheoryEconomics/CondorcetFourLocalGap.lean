import AFTD.Prelude

/-!
# condorcet_four_local_gap

Topic: social_choice   Node: e6c849e4e4ca

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

A finite-radius, integer, four-child score rule approximately follows the triangular fold with independent marks and disjoint cutoff windows. For every consistent acyclic identification of its inputs there is a low threshold j where the fraction with root below j exceeds the fraction with all four children below j minus nine times the tolerance by at most q/10000.
-/

def condorcet_four_local_gap (q : ℕ) : Prop :=
  ∃ (N b r : ℕ) (t : Fin N → ℕ) (f : (List (Fin 4) → Fin N) → ℕ),
    10000 ≤ N ∧ 0 < b ∧ (∀ i, t i + 2*b ≤ 4*b*b) ∧
    (∀ i j, i < j → 2*t i < t j) ∧
    (∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v) ∧
    (∀ u, let m := Finset.univ.sup fun i : Fin 4 => f (fun p => u (i :: p))
          let z := min m (2*t (u []) - m)
          Nat.dist (f u) (min (4*b*b) (z + 8*b - z/b)) ≤ b) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (c : List (Fin 4) → X),
      (∀ p w : List (Fin 4), p.length ≤ r → w.length ≤ r → c p = c w →
        ∀ i, c (p ++ [i]) = c (w ++ [i])) →
      (∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x) →
        ∃ x ∈ W, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) →
      ∃ j : ℕ, 9*b < j ∧ (∀ i, j ≤ t i) ∧
        10000 * (Finset.univ.filter (fun u : X → Fin N => f (fun p => u (c p)) < j)).card ≤
          q * Fintype.card (X → Fin N) + 10000 * (Finset.univ.filter (fun u : X → Fin N =>
            (Finset.univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) + 9*b < j)).card
