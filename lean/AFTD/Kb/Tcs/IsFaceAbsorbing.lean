import AFTD.Prelude
import AFTD.Kb.Tcs.FaceSubcube

/-!
# is_face_absorbing

Topic: combinatorics   Node: e17913c929f4

Provenance: formalization of a published result. Source: arXiv:2612.31706 Section 3

A face $f : \mathrm{Fin}\,d \to \mathrm{Option}\,\mathrm{Bool}$ is absorbing in an out-map $\Psi : (\mathrm{Fin}\,d \to \mathrm{Bool}) \to (\mathrm{Fin}\,d \to \mathrm{Bool})$ if for every vertex $v$ in the subcube $F(f)$ and every coordinate $i$ that is fixed in $f$ ($f(i) \ne \mathrm{none}$), $\Psi(v)_i = \mathrm{false}$.
-/

/-- A face is absorbing if all edges leaving vertices of the face along fixed dimensions point inward. -/
def is_face_absorbing {d : ℕ} (f : Fin d → Option Bool) (Ψ : (Fin d → Bool) → (Fin d → Bool)) : Prop := ∀ v ∈ face_subcube f, ∀ i : Fin d, f i ≠ none → Ψ v i = false
