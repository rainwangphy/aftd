import AFTD.Prelude
import AFTD.Kb.Tcs.CliffordP0

/-!
# canonicalCodeState

Topic: quantum   Node: dff243350320

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (20)

The canonical Clifford code state ρ_x^{can} = 2 P_0 |x⟩⟨x| P_0 on the n-qubit space for input bit string x ∈ {0,1}^n.
-/

/-- The canonical Clifford code state rho_x = 2 P_0 |x><x| P_0 on the n-qubit space for input bit string x. -/
noncomputable def canonicalCodeState (n : ℕ) (x : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (2 : ℂ) • (cliffordP0 n * Matrix.of (fun u v => if u = x ∧ v = x then 1 else 0) * cliffordP0 n)
