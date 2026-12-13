import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# split_sides_two_weakly_compatible_decidable

Topic: combinatorics   Node: a9a450d1281d

Provenance: helper lemma. step towards two_weakly_compatible_circular_completion_exact_maximum

The predicate 'S is 2-weakly compatible' is decidable for every finite family S of subsets of Fin n.
-/

/-- Decidability instance for 2-weak compatibility, enabling kernel `decide` on concrete label counts. -/
instance split_sides_two_weakly_compatible_decidable {n : ℕ} (S : Finset (Finset (Fin n))) :
    Decidable (split_sides_two_weakly_compatible S) := by
  unfold split_sides_two_weakly_compatible
  infer_instance
