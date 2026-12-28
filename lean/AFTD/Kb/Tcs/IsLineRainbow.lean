import AFTD.Prelude
import AFTD.Kb.Tcs.CoordinateLine
import AFTD.Kb.Tcs.HammingCubeGraph

/-!
# IsLineRainbow

Topic: graphs   Node: 0bac59c20fc6

Provenance: formalization of a published result. Source: arXiv:2612.38329 Section 1

Given a dimension d : ℕ, a type α, and vertices u, v : Fin d → α, a walk p : (hammingCubeGraph d α).Walk u v is line-rainbow (IsLineRainbow p) if for every coordinate line L : CoordinateLine d α and all edges e₁, e₂ ∈ p.edges, if every vertex in e₁ lies in L.1 and every vertex in e₂ lies in L.1, then e₁ = e₂.
-/

/-- A walk in the Hamming graph is line-rainbow if no two of its edges lie on the same coordinate line. -/
def IsLineRainbow {d : ℕ} {α : Type*} {u v : Fin d → α} (p : (hammingCubeGraph d α).Walk u v) : Prop := ∀ (L : CoordinateLine d α) (e₁ e₂ : Sym2 (Fin d → α)),
    e₁ ∈ p.edges → e₂ ∈ p.edges →
    (∀ x ∈ e₁, x ∈ L.1) → (∀ x ∈ e₂, x ∈ L.1) → e₁ = e₂
