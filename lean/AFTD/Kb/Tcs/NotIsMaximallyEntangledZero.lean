import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximallyEntangled

/-!
# not_is_maximally_entangled_zero

Topic: quantum   Node: 127adfaa6c47

Provenance: helper lemma. arXiv:2612.09574 "Maximally entangled states are non-displaceable in prime-power local dimensions", Section 2.2

The zero vector is not a maximally entangled state on any nonempty finite bipartite system d × d.
-/

/-- The zero vector is not a maximally entangled state on a nonempty finite system. -/
theorem not_is_maximally_entangled_zero {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    ¬ is_maximally_entangled (fun (_ : d × d) => (0 : ℂ)) := by
  intro h
  unfold is_maximally_entangled at h
  obtain ⟨x⟩ : Nonempty d := inferInstance
  have h_eq := congr_fun (congr_fun h x) x
  simp at h_eq
  have h_ne : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  exact h_ne h_eq.symm
