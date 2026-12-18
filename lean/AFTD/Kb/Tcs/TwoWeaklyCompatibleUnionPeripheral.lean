import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatibleWitnessCard
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_union_peripheral

Topic: combinatorics   Node: 9f875ff9ea6c

Provenance: helper lemma. step towards two_weakly_compatible_split_system_exact_maximum

A side of cardinality at most 2, or at least n-2, can never be the witness of a forbidden 2-anchor pattern (a witness needs 3 <= |B| <= n-3); hence adding any family of such peripheral sides to a 2-weakly compatible family keeps it 2-weakly compatible.
-/

/-- Peripheral sides are invisible witnesses, so they can be adjoined to any 2-weakly compatible family for free. -/
theorem two_weakly_compatible_union_peripheral {n : ℕ} (S T : Finset (Finset (Fin n)))
    (hS : split_sides_two_weakly_compatible S)
    (hT : ∀ B ∈ T, B.card ≤ 2 ∨ n - 2 ≤ B.card) :
    split_sides_two_weakly_compatible (S ∪ T) := by
  rintro ⟨p,q,A,hpq,hp,hq,hA,h⟩
  refine hS ⟨p,q,A,hpq,hp,hq,hA,?_⟩
  intro a ha
  obtain ⟨B,hB,hb,ht⟩ := h a ha
  rcases Finset.mem_union.mp hB with hB|hB
  · exact ⟨B,hB,hb,ht⟩
  · have := split_sides_two_weakly_compatible_witness_card hpq hA hp hq ha hb ht
    have := hT B hB
    omega
