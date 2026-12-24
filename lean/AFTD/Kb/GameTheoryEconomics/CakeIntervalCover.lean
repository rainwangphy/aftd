import AFTD.Prelude

/-!
# cake_interval_cover

Topic: fair_division   Node: a4a245a05292

Provenance: original. Related work: Original certificate characterization for the general cost curve left open in Grenfell, The first query saving in envy-free cake cutting, https://hexagonmath.org/pdf/2612.03429v1, §§1, 6, 10. Here outputs are finite interval partitions. Follow-up to cake_finite_query_game_criterion.

Take implicit natural parameters n, m, t. In order the explicit inputs are who from Fin t to Fin n, lo and hi from Fin t to ℕ, w from Fin m to ℕ, i in Fin n, r in ℕ, d from Fin m to ℤ and u in ℝ. All row labels are in Fin n. Given t interval queries with row who h and range [lo h,hi h) of cell indices and common natural weights w on m cells, an interval cover for row i before index r, demand d and real bound u consists of an integer constant z and integer coefficients a h, all of absolute value at most m. The function f on cells is z plus the sum of a h over queries h with h.val < r, who h = i and lo h ≤ cell index < hi h. Require d l ≤ f l on every cell l and the sum of w l times f l over all cells, cast to a real, at most u. The cost is not divided by the total weight.
-/

def cake_interval_cover {n m t : ℕ} (who : Fin t → Fin n) (lo hi : Fin t → ℕ)
    (w : Fin m → ℕ) (i : Fin n) (r : ℕ) (d : Fin m → ℤ) (u : ℝ) : Prop := ∃ (z : ℤ) (a : Fin t → ℤ), |z| ≤ (m : ℤ) ∧ (∀ h, |a h| ≤ (m : ℤ)) ∧
    let f : Fin m → ℤ := fun l => z + ∑ h : Fin t,
      if h.val < r ∧ who h = i ∧ lo h ≤ l.val ∧ l.val < hi h then a h else 0
    (∀ l, d l ≤ f l) ∧ ((∑ l, (w l : ℤ) * f l : ℤ) : ℝ) ≤ u
