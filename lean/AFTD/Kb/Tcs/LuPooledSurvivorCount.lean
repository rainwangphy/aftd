import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective

/-!
# lu_pooled_survivor_count

Topic: graphs   Node: a372fae06d92

Provenance: formalization of a published result. Source: OP-3550

For a field F in Type and natural numbers n and j, lu_pooled_survivor_count F n j is the Nat.card of the subtype of triples t in F × Polynomial F × Polynomial F satisfying t.1 ≠ 0, LUShift.State n t.1 t.2.1 t.2.2, t.2.1.natDegree = n - 1, and for all natural numbers i ≤ j, ((LUShift.shift n t.1)^[i] t.2).1.natDegree = n - 1.
-/

/-- Number of starting triples (K, B, P) with deg B = n - 1 surviving through step j under the LU complementary factor shift. -/
noncomputable def lu_pooled_survivor_count (F : Type) [Field F] (n j : ℕ) : ℕ :=
  Nat.card { t : F × Polynomial F × Polynomial F //
    t.1 ≠ 0 ∧ LUShift.State n t.1 t.2.1 t.2.2 ∧ t.2.1.natDegree = n - 1 ∧
    ∀ i ≤ j, ((LUShift.shift n t.1)^[i] t.2).1.natDegree = n - 1 }
