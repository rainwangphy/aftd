import AFTD.Prelude

/-!
# strictly_interlaces

Topic: combinatorics   Node: cf70cfd233be

Provenance: formalization of a published result. Source: arXiv:2612.06072, Section 1 / Liu and Wang (2007)

For two polynomials f and g with real coefficients, strictly_interlaces f g is the proposition that: (1) 0 < f.leadingCoeff; (2) 0 < g.leadingCoeff; (3) all roots of f are real and simple, f.roots.toFinset.card = f.natDegree; (4) all roots of g are real and simple, g.roots.toFinset.card = g.natDegree; (5) 1 ≤ f.natDegree; (6) g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1; and (7) for every root s of f in f.roots, (Polynomial.derivative f).eval s * g.eval s < 0.
-/

/-- Strict interlacing relation f ≺ g for real polynomials with simple real roots. -/
def strictly_interlaces (f g : Polynomial ℝ) : Prop := 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
  f.roots.toFinset.card = f.natDegree ∧
  g.roots.toFinset.card = g.natDegree ∧
  1 ≤ f.natDegree ∧
  (g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1) ∧
  ∀ s ∈ f.roots, (Polynomial.derivative f).eval s * g.eval s < 0
