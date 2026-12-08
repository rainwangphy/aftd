import AFTD.Prelude
import AFTD.Kb.Tcs.GridCorrectorY
import AFTD.Kb.Tcs.GridCorrectorW

/-!
# grid_corrector

Topic: information   Node: df552a6cc58a

Provenance: formalization of a published result. Source: arXiv:2612.07561 Section 2

For implicit parameters $n, k \in \mathbb{N}$ and an abelian group $G$, given a received word $f : (\mathrm{Fin}\,n \to \mathrm{Fin}\,k) \to G$ and points $x, z : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$, \texttt{grid\_corrector} outputs $f(\mathrm{grid\_corrector\_y}(x, z)) - (k - 1) \bullet f(z) + k \bullet f(\mathrm{grid\_corrector\_w}(x, z)) \in G$.
-/

/-- The three-query grid local corrector evaluating f~(y) - (k-1) • f~(z) + k • f~(w). -/
def grid_corrector {n k : ℕ} {G : Type*} [AddCommGroup G]
    (f : (Fin n → Fin k) → G) (x z : Fin n → Fin k) : G :=
  f (grid_corrector_y x z) - (k - 1) • f z + k • f (grid_corrector_w x z)
