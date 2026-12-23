import AFTD.Prelude
import AFTD.Kb.Tcs.FaceSubcube

/-!
# is_safe_for_face

Topic: combinatorics   Node: 9b6c9d7b4d3c

Provenance: formalization of a published result. Source: arXiv:2612.31706 Section 3

A vertex $v : \mathrm{Fin}\,d \to \mathrm{Bool}$ outside the subcube $F(f)$ is safe for a face $f$ under an out-map $\Psi$ if there exists a coordinate $i$ and a bit $b$ such that $f(i) = \mathrm{some}(b)$, $v(i) \ne b$, and $\Psi(v)_i = \mathrm{true}$.
-/

/-- A vertex outside a face is safe for the face if it has an outgoing edge directed toward the face. -/
def is_safe_for_face {d : ℕ} (f : Fin d → Option Bool) (Ψ : (Fin d → Bool) → (Fin d → Bool)) (v : Fin d → Bool) : Prop := v ∉ face_subcube f ∧ ∃ (i : Fin d) (b : Bool), f i = some b ∧ v i ≠ b ∧ Ψ v i = true
