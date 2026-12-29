import AFTD.Prelude
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupFirstLevelOffsets
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity

/-!
# numerical_semigroup_v_all

Topic: elementary_number_theory   Node: 49d5564461ba

Provenance: formalization of a published result. Source: arXiv:2612.31370 Section 4, Lemma 4.6

For a numerical semigroup S with multiplicity m and conductor c, let X be the finite set of offsets g in [1, c) such that m + g is a minimal generator of S below c (the set numerical_semigroup_first_level_offsets S), and let L be the set of elements of S strictly below c. The quantity numerical_semigroup_v_all S is the number of pairs (g, z) in X × L such that the slot value w_u + j * (m + g) is at least c + m, where u = z % m, w_u is the least element of S congruent to u modulo m, and j = (z - w_u) / m + 1.
-/

/-- The number V_all of pairs (g, z) in X × (S ∩ [0, c)) whose slot value is at least c + m. -/
noncomputable def numerical_semigroup_v_all (S : NumericalSemigroup) : ℕ := open scoped Classical in
  let m := numerical_semigroup_multiplicity S
  let c := numerical_semigroup_conductor S
  let X : Finset ℕ := (Finset.Ico 1 c).filter (fun g => g ∈ numerical_semigroup_first_level_offsets S)
  let L : Finset ℕ := (Finset.Iio c).filter (fun z => z ∈ (S.toAddSubmonoid : Set ℕ))
  let slot_val (g z : ℕ) : ℕ :=
    let u := z % m
    let w_u := sInf {s ∈ (S.toAddSubmonoid : Set ℕ) | s % m = u}
    let j := (z - w_u) / m + 1
    w_u + j * (m + g)
  ((X ×ˢ L).filter (fun ⟨g, z⟩ => c + m ≤ slot_val g z)).card
