import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternOccurrence

/-!
# dow_pattern_occurrence_is_contained_in

Topic: combinatorics   Node: 6987c9ec8c2b

Provenance: formalization of a published result. Source: arXiv:2612.00880 Definition 2.2

A pattern occurrence occ₁ in w is contained in another pattern occurrence occ₂ in w if the index intervals of both blocks of occ₁ are contained in the corresponding blocks of occ₂.
-/

/-- An occurrence is contained in another occurrence if its two blocks are subintervals of the corresponding blocks. -/
def dow_pattern_occurrence_is_contained_in {α : Type*} {w : List α} (occ₁ occ₂ : DowPatternOccurrence w) : Prop := occ₂.u.length ≤ occ₁.u.length ∧
  occ₁.u.length + occ₁.p.length ≤ occ₂.u.length + occ₂.p.length ∧
  occ₂.u.length + occ₂.p.length + occ₂.v.length ≤ occ₁.u.length + occ₁.p.length + occ₁.v.length ∧
  occ₁.u.length + occ₁.p.length + occ₁.v.length + occ₁.q.length ≤
    occ₂.u.length + occ₂.p.length + occ₂.v.length + occ₂.q.length
