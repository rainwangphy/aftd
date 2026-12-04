import AFTD.Prelude
import AFTD.Kb.Tcs.RadoLinUnit

/-!
# open_problem_2903_of_eq_mul_sq

Topic: combinatorics   Node: 974554dd5e76

Provenance: helper lemma. arXiv:2612.02949, Section 5

For natural numbers k and l with 1 ≤ l, if rado_lin_unit k l = k * l ^ 2, then there exists an integer h_idx ∈ Finset.Icc 1 l such that rado_lin_unit k l = k * l * (l - h_idx + 1).
-/

/-- Connecting the asymptotic value f(L_k, U_l) = k * l^2 from Theorem 3.3 to the formula with h = 1. -/
theorem open_problem_2903_of_eq_mul_sq (k l : ℕ) (hl : 1 ≤ l)
    (h : rado_lin_unit k l = k * l ^ 2) :
    ∃ h_idx ∈ Finset.Icc 1 l, rado_lin_unit k l = k * l * (l - h_idx + 1) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hl⟩,
    h.trans ((congrArg (fun x => k * x) (pow_two l)).trans
      ((Nat.mul_assoc k l l).symm.trans
        (congrArg (fun x => k * l * x) (Nat.sub_add_cancel hl).symm)))⟩
