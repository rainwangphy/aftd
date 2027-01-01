import AFTD.Prelude

/-!
# linearizedWengerGraph

Topic: graphs   Node: 2d454c640878

Provenance: formalization of a published result. Source: Cao, Lu, Wan, L.-P. Wang and Q. Wang, Linearized Wenger graphs, https://arxiv.org/pdf/1412.0179 §1, equation (1.1) with the linearized polynomials. Zero-based coordinates, using the same formula for every field and natural m.

For a natural number m and a field F, linearizedWengerGraph m F is the simple bipartite graph on two disjoint copies of F^(m+1), indexed from zero. Writing p for the ring characteristic of F, a left point x and a right line l are adjacent exactly when x_(j+1) + l_(j+1) = x_0 · (l_0)^(p^j) for every 0 ≤ j < m. There are no edges within a part.
-/

def linearizedWengerGraph (m : ℕ) (F : Type*) [Field F] : SimpleGraph ((Fin (m + 1) → F) ⊕ (Fin (m + 1) → F)) := {
  Adj := fun v w => match v, w with
    | Sum.inl x, Sum.inr l => ∀ j : Fin m, x j.succ + l j.succ = x 0 * (l 0) ^ (ringChar F ^ j.val)
    | Sum.inr l, Sum.inl x => ∀ j : Fin m, x j.succ + l j.succ = x 0 * (l 0) ^ (ringChar F ^ j.val)
    | _, _ => False
  symm := ⟨by
    rintro (x | l) (x' | l') h
    · contradiction
    · exact h
    · exact h
    · contradiction⟩
  loopless := ⟨by
    rintro (x | l) h <;> contradiction⟩
}
