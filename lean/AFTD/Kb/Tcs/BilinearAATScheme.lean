import AFTD.Prelude

/-!
# BilinearAATScheme

Topic: algebraic_complexity   Node: 64725dec0801

Provenance: formalization of a published result. Source: arXiv:2612.24224 Definition 2.1

Parameterized by natural numbers b, g, q and a type R, a BilinearAATScheme bundles families u and v of g matrices of size b by b over R for general products, a family w of q matrices of size b by b over R for self-transpose products, and reconstruction coefficient maps α, β : Fin b → Fin b → Fin g → R and γ : Fin b → Fin b → Fin q → R.
-/

/-- A bilinear scheme of block size b for computing A Aᵀ using g general products and q self-transpose products over a commutative ring R. -/
structure BilinearAATScheme (b g q : ℕ) (R : Type*) where
  u : Fin g → Matrix (Fin b) (Fin b) R
  v : Fin g → Matrix (Fin b) (Fin b) R
  w : Fin q → Matrix (Fin b) (Fin b) R
  α : Fin b → Fin b → Fin g → R
  β : Fin b → Fin b → Fin g → R
  γ : Fin b → Fin b → Fin q → R
