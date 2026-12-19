import AFTD.Prelude

/-!
# evalGapPoly

Topic: elementary_number_theory   Node: 342555b22268

Provenance: formalization of a published result. Source: arXiv:2612.28014 Theorem 3.2 (14)

Given parameters p, q : ℕ, implicit bounds {α β : ℕ}, a multivariate polynomial P : MvPolynomial (Fin α ⊕ Fin β) ℤ with integer coefficients, and gap functions g : Fin α → ℕ and h : Fin β → ℕ, evalGapPoly p q P g h returns the integer obtained by evaluating P via MvPolynomial.eval at the assignment mapping Sum.inl i to (p : ℤ) ^ (g i) and Sum.inr j to (q : ℤ) ^ (h j).
-/

/-- Evaluation of multivariate gap polynomial at powers p^{g_i} and q^{h_j} -/
noncomputable def evalGapPoly (p q : ℕ) {α β : ℕ} (P : MvPolynomial (Fin α ⊕ Fin β) ℤ)
    (g : Fin α → ℕ) (h : Fin β → ℕ) : ℤ := MvPolynomial.eval (fun s => match s with
  | Sum.inl i => (p : ℤ) ^ (g i)
  | Sum.inr j => (q : ℤ) ^ (h j)) P
