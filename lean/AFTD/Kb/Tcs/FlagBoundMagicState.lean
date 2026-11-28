import AFTD.Prelude
import AFTD.Kb.Tcs.PauliString
import AFTD.Kb.Tcs.PauliMatrix
import AFTD.Kb.Tcs.PauliBasis
import AFTD.Kb.Tcs.InstFintypePauliString

/-!
# flag_bound_magic_state

Topic: quantum   Node: b8bd4de5e1b6

Provenance: formalization of a published result. Source: arXiv:2611.34872 Eq. (16)

The three-qubit bound magic density matrix rho_B is defined by applying the flag Pauli channel F to the projector |phi_+><phi_+|, where |phi_+> = (|0,0,0> + |+,+,+>) / sqrt(2(1 + 1/sqrt(8))) and F(rho) = (1/8) rho + (1/24) sum_{P in P_flag} P rho P with P_flag the 21 three-qubit Paulis having an even number of Y factors and not belonging to {I,Z}^3 or {I,X}^3.
-/

open Classical in
open scoped BigOperators in
/-- The flag-based three-qubit bound magic state rho_B = F(|phi_+><phi_+|). -/
noncomputable def flag_bound_magic_state : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  ((1 : ℂ) / 8) • proj_phi_plus +
    ((1 : ℂ) / 24) • ∑ P ∈ flag_paulis, pauliMatrix P * proj_phi_plus * pauliMatrix P
where
  flag_paulis : Finset (PauliString 3) :=
    Finset.filter (fun p =>
      Even (Finset.card (Finset.filter (fun i => p i = PauliBasis.Y) Finset.univ)) ∧
      ¬ (∀ i, p i = PauliBasis.I ∨ p i = PauliBasis.Z) ∧
      ¬ (∀ i, p i = PauliBasis.I ∨ p i = PauliBasis.X)) Finset.univ
  u : (Fin 3 → Fin 2) → ℂ := fun x => if x = (fun _ => 0) then 1 else 0
  t : ℝ := 1 / Real.sqrt 8
  v : (Fin 3 → Fin 2) → ℂ := fun _ => (t : ℂ)
  phi_plus : (Fin 3 → Fin 2) → ℂ :=
    fun x => (u x + v x) / (Real.sqrt (2 * (1 + t)) : ℂ)
  proj_phi_plus : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    Matrix.vecMulVec phi_plus (star phi_plus)
