import AFTD.Prelude
import AFTD.Kb.Tcs.PhiMaxDiagEqOne
import AFTD.Kb.Tcs.PhiMax

/-!
# op_4069_diagonal_case

Topic: combinatorics   Node: 26ba75fe9eeb

Provenance: original. Related work: folklore

For all natural numbers p ≥ 3, the supremum phi_max p p p of minimal (p, p)-covers equals the maximum of (Nat.choose p p)^2 and the supremum over q in the half-open interval [p - 1, p) of (Nat.choose q (p - 1)) * (p - q)^(p + 1).
-/

/-- Diagonal case k = p of OP-4069: phi_max p p p equals the two-extremal sunflower formula (which evaluates to 1). -/
theorem op_4069_diagonal_case : ∀ (p : ℕ) (hp : 3 ≤ p), phi_max p p p = max ((Nat.choose p p) ^ 2) ((Finset.Ico (p - 1) p).sup (fun q => Nat.choose q (p - 1) * (p - q) ^ (p + 1))) := by
  intro p hp
  rw [phi_max_diag_eq_one p (by omega)]
  have hp_eq : p = (p - 1) + 1 := by omega
  have hsup : (Finset.Ico (p - 1) p).sup (fun q => Nat.choose q (p - 1) * (p - q) ^ (p + 1)) = 1 := by
    conv_lhs =>
      arg 1
      arg 2
      rw [hp_eq]
    rw [Nat.Ico_succ_singleton, Finset.sup_singleton]
    have h1 : Nat.choose (p - 1) (p - 1) = 1 := Nat.choose_self (p - 1)
    have h2 : p - (p - 1) = 1 := by omega
    rw [h1, h2, one_pow, mul_one]
  rw [hsup, Nat.choose_self p, one_pow, max_self]
