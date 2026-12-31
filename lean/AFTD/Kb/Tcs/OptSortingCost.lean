import AFTD.Prelude

/-!
# opt_sorting_cost

Topic: online_algorithms   Node: d39316bd559d

Provenance: original. Related work: arXiv:2610.15438, Eq. (1)

For an input vector x : Fin n → ℝ, opt_sorting_cost x is the difference between the maximum and minimum values of x over Fin n if 0 < n, and 0 if n = 0.
-/

/-- The offline optimal sorting cost of multiset x, equal to max x - min x. -/
noncomputable def opt_sorting_cost {n : ℕ} (x : Fin n → ℝ) : ℝ := if h : 0 < n then
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h
    Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x
  else 0
