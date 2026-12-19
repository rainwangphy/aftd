import AFTD.Prelude

/-!
# is_s3_free

Topic: combinatorics   Node: 85093b1dada0

Provenance: formalization of a published result. Source: arXiv:2612.28583 Definition 1.1

A family of triangles on the cyclically ordered vertices Z/nZ is S_3-free if no two triangles share exactly one vertex with their opposite chords properly crossing.
-/

/-- Predicate that a family of triangles on ZMod n is S_3-free (no two triangles form an S_3 configuration). -/
def is_s3_free {n : ℕ} (H : Finset (Finset (ZMod n))) : Prop := ∀ ⦃T₁ T₂⦄, T₁ ∈ H → T₂ ∈ H → ¬ ∃ v a c b d : ZMod n,
    T₁ ∩ T₂ = {v} ∧
    T₁ \ {v} = {a, c} ∧
    T₂ \ {v} = {b, d} ∧
    let c_val := (c - a).val
    let b_val := (b - a).val
    let d_val := (d - a).val
    ((b_val < c_val ∧ c_val < d_val) ∨ (d_val < c_val ∧ c_val < b_val))
