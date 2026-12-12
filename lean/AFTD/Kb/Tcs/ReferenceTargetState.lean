import AFTD.Prelude
import AFTD.Kb.Tcs.BellReferenceVec

/-!
# reference_target_state

Topic: quantum   Node: ecacb464aeb3

Provenance: formalization of a published result. Source: arXiv:2612.01489, Eq. 14

For dimensions d, dA', dB', dE : ℕ, an ancillary state η on ((Fin dA' × Fin dB') × Fin dE) → ℂ, and grouped index idx = (((a0, a'), (b0, b')), e) in ((Fin d × Fin dA') × (Fin d × Fin dB')) × Fin dE, reference_target_state η idx equals bell_reference_vec d a0 b0 * η ((a', b'), e).
-/

/-- Components of the reference target state |Phi_d> (x) |eta> (arXiv:2612.01489 Eq. 14). -/
noncomputable def reference_target_state {d dA' dB' dE : ℕ}
    (η : ((Fin dA' × Fin dB') × Fin dE) → ℂ)
    (idx : ((Fin d × Fin dA') × (Fin d × Fin dB')) × Fin dE) : ℂ := let a0 := idx.1.1.1
  let a' := idx.1.1.2
  let b0 := idx.1.2.1
  let b' := idx.1.2.2
  let e := idx.2
  bell_reference_vec d a0 b0 * η ((a', b'), e)
