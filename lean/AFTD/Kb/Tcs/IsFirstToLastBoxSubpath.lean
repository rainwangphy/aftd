import AFTD.Prelude
import AFTD.Kb.Tcs.IntBoxMem
import AFTD.Kb.Tcs.IntBox

/-!
# is_first_to_last_box_subpath

Topic: graphs   Node: d36f3b75a3ba

Provenance: formalization of a published result. Source: arXiv:2611.36548 Lemma 5

A subpath Q of a directed path P is the subpath from its first to its last vertex in an integer box B under embedding phi if P decomposes as P₁ ++ Q ++ P₂ where neither P₁ nor P₂ contains any vertex whose image lies in B, while the first and last vertices of Q both have images in B.
-/

/-- Subpath of P from its first to its last vertex in an integer box B. -/
def is_first_to_last_box_subpath {V : Type*} {k : ℕ} (B : IntBox k) (phi : V → Fin k → ℤ)
    (Q P : List V) : Prop := ∃ P₁ P₂ : List V,
    P = P₁ ++ Q ++ P₂ ∧
    (∀ v ∈ P₁, ¬ (int_box_mem B (phi v))) ∧
    (∀ v ∈ P₂, ¬ (int_box_mem B (phi v))) ∧
    (∃ x, Q.head? = some x ∧ int_box_mem B (phi x)) ∧
    (∃ y, Q.getLast? = some y ∧ int_box_mem B (phi y))
