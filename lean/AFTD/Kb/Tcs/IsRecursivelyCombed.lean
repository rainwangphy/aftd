import AFTD.Prelude
import AFTD.Kb.Tcs.FacetOrientation

/-!
# is_recursively_combed

Topic: combinatorics   Node: d6a05e65b8d9

Provenance: formalization of a published result. Source: arXiv:2612.31706 Section 2

An out-map $\Psi$ on the hypercube $\{0,1\}^d$ is recursively combed if either $d = 0$, or $d = n+1$ and there exists a dimension $i$ combed towards a bit $b$ (meaning $v(i) \oplus \Psi(v)_i = b$ for all vertices $v$) such that both facet restrictions along coordinate $i$ (with values $\mathrm{false}$ and $\mathrm{true}$) are recursively combed.
-/

/-- An out-map is recursively combed if there is a combed dimension whose two facets are recursively combed. -/
def is_recursively_combed : ∀ {d : ℕ}, ((Fin d → Bool) → (Fin d → Bool)) → Prop
  | 0, _ => True
  | n + 1, Ψ => ∃ (i : Fin (n + 1)) (b : Bool),
      (∀ v, (v i ^^ Ψ v i) = b) ∧
      is_recursively_combed (facet_orientation n Ψ i false) ∧
      is_recursively_combed (facet_orientation n Ψ i true)
