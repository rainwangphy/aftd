import AFTD.Prelude

/-!
# cycle_chords_near_parity_trees

Topic: graphs   Node: d24874ce3f40

Provenance: original. Related work: Proposed stability formulation based on Pérez Álvaro and Shen, arXiv:2612.13631, Section 2.

For natural n,k, a finset F of unordered vertex pairs on Fin n and a real C, there exist a common real offset a, an ordering u(e),v(e) of the two endpoints of each e in F and labels i(e),j(e) in Fin (2*k) of the same parity. Each endpoint lies within C vertex steps of its assigned mark modulo n. More precisely, for each e there are integers q,r with |u(e)−a−n(q+i(e)/(2k))| ≤ C and |v(e)−a−n(r+j(e)/(2k))| ≤ C using real arithmetic. Every Boolean function on the 2k labels agreeing on all pairs i(e),j(e) is constant on each parity class. Labels are assigned per edge end, so different occurrences of a vertex need not share a label. No cardinality assumption is part of this predicate.
-/

/-- Endpoint assignment to a rotated regular grid, with edge labels connecting each parity class. At 2k−2 edges these are two trees for k ≥ 1. -/
def cycle_chords_near_parity_trees (n k : ℕ) (F : Finset (Sym2 (Fin n))) (C : ℝ) : Prop :=
  ∃ (a : ℝ) (u v : ↥F → Fin n) (i j : ↥F → Fin (2 * k)),
    (∀ e : ↥F, s(u e, v e) = e.val ∧ (i e).val % 2 = (j e).val % 2 ∧
      ∃ q r : ℤ,
        |((u e).val : ℝ) - a - (n : ℝ) * ((q : ℝ) + ((i e).val : ℝ) / (2 * (k : ℝ)))| ≤ C ∧
        |((v e).val : ℝ) - a - (n : ℝ) * ((r : ℝ) + ((j e).val : ℝ) / (2 * (k : ℝ)))| ≤ C) ∧
    ∀ f : Fin (2 * k) → Bool, (∀ e : ↥F, f (i e) = f (j e)) →
      ∀ x y : Fin (2 * k), x.val % 2 = y.val % 2 → f x = f y
