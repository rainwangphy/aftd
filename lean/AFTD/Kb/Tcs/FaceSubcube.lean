import AFTD.Prelude

/-!
# face_subcube

Topic: combinatorics   Node: 2873221b9f08

Provenance: formalization of a published result. Source: arXiv:2612.31706 Section 2

For a face $f : \mathrm{Fin}\,d \to \mathrm{Option}\,\mathrm{Bool}$ of the hypercube $\{0,1\}^d$, the subcube $F(f)$ is the set of vertices $v : \mathrm{Fin}\,d \to \mathrm{Bool}$ such that for every coordinate $i$ and every bit $b$, if $f(i) = \mathrm{some}(b)$ then $v(i) = b$.
-/

/-- The subcube F(f) of vertices compatible with a face f. -/
def face_subcube {d : ℕ} (f : Fin d → Option Bool) : Set (Fin d → Bool) := {v | ∀ i b, f i = some b → v i = b}
