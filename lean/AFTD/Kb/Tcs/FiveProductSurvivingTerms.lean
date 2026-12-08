import AFTD.Prelude

/-!
# five_product_surviving_terms

Topic: algebraic_complexity   Node: 937a1bb63d2f

Provenance: formalization of a published result. Source: arXiv:2612.07975 Lemma 5.1 -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

The set of index sequences $\sigma \in (\text{Fin } 5)^M$ having at least $m$ coordinates $s$ where $\sigma(s) \neq 4$.
-/

/-- The set of term sequences in (Fin 5)^M taking values in {0,1,2,3} in at least m coordinates. -/
def five_product_surviving_terms (M m : ℕ) : Finset (Fin M → Fin 5) :=
  Finset.univ.filter (fun σ => m ≤ (Finset.univ.filter (fun s => σ s ≠ 4)).card)
