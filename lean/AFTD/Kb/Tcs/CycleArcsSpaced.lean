import AFTD.Prelude

/-!
# cycle_arcs_spaced

Topic: graphs   Node: 4424ddd7a482

Provenance: formalization of a published result. Source: arXiv:2612.13631, OP-3534

Given n, k, m : ℕ, h : Fin (2 * k) → ℤ, and v : Fin (2 * k) → Fin n, cycle_arcs_spaced n k m h v asserts that either in cyclic order (v ⟨(j.val + 1) % (2 * k), _⟩).val - (v j).val ≡ m + h j [ZMOD n] for all j : Fin (2 * k), or in reversed cyclic order (v j).val - (v ⟨(j.val + 1) % (2 * k), _⟩).val ≡ m + h j [ZMOD n] for all j : Fin (2 * k).
-/

/-- Predicate that cycle endpoints v have arc gaps m + h_j in cyclic or countercyclic order. -/
def cycle_arcs_spaced (n k m : ℕ) (h : Fin (2 * k) → ℤ) (v : Fin (2 * k) → Fin n) : Prop := (∀ (j : Fin (2 * k)),
    have : (j.val + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by have := j.isLt; omega)
    let next : Fin (2 * k) := ⟨(j.val + 1) % (2 * k), this⟩
    ((v next).val - (v j).val : ℤ) ≡ ((m : ℤ) + h j) [ZMOD (n : ℤ)]) ∨
  (∀ (j : Fin (2 * k)),
    have : (j.val + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by have := j.isLt; omega)
    let next : Fin (2 * k) := ⟨(j.val + 1) % (2 * k), this⟩
    ((v j).val - (v next).val : ℤ) ≡ ((m : ℤ) + h j) [ZMOD (n : ℤ)])
