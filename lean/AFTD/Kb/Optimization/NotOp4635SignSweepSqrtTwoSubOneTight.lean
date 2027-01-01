import AFTD.Prelude
import AFTD.Kb.Optimization.SignSweepGridStability
import AFTD.Kb.Optimization.SignSweepPrefixProcess
import AFTD.Kb.Optimization.SignSweepTaggedGuarantee
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.Optimization.SubmodularPrefixMarginal
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# not_op_4635_sign_sweep_sqrt_two_sub_one_tight

Topic: submodular   Node: 228b9b827abb

Provenance: original. Related work: OP-4635, IN-3594. Refutation of tightness for Algorithm 2 in arXiv:2612.43047, the question after Lemma 3.8. Finite argument in state/campaigns/op_4635_sign_sweep_sqrt_two_sub_one_tight/grid.md. Compare arXiv:2610.38865 §2.4 and Proposition 2.12 on the raw chain certificate.

The theorem is the negation of the following assertion of tightness for SignSweep. For every real c greater than √2−1 there exist a natural number n and a function f from Finset (Fin n) to ℝ such that f is everywhere nonnegative, f satisfies is_submodular, f is positive on some set, and the sum of f(submodular_sign_sweep f π) over all permutations π of Fin n, divided by n!, is strictly less than c times the maximum of f over all subsets of Fin n. SignSweep returns all elements whose insertion in the permutation prefix gives a strictly positive increase in f.
-/

namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
theorem guarantee (f : Finset (Fin n) → ℝ) (hf : is_submodular f) (lo : ∀ S, 0 ≤ f S)
    (pos : ∃ S, 0 < f S) :
    gridTarget * univ.sup' univ_nonempty f ≤
      (∑ π : Equiv.Perm (Fin n), f (submodular_sign_sweep f π)) / (Nat.factorial n : ℝ) := by
  let H := univ.sup' univ_nonempty f
  obtain ⟨S,hS⟩ := pos
  have hp : 0 < H := lt_of_lt_of_le hS (le_sup' f (mem_univ S))
  obtain ⟨O,_,ho⟩ := exists_mem_eq_sup' univ_nonempty f
  let F := fun s => f s / H
  have sub : is_submodular F := by
    intro s t j st jt
    unfold F
    rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (hf s t j st jt) hp.le
  have norm : F O = 1 := by
    change H = f O at ho
    rw [show F O = f O / H from rfl, ← ho, div_self hp.ne']
  have hi (s) : F s ≤ 1 := (div_le_one hp).mpr (le_sup' f (mem_univ s))
  have lo' (s) : 0 ≤ F s := div_nonneg (lo s) hp.le
  letI : NeZero gridSize := ⟨by norm_num [gridSize]⟩
  have h := from_order sub lo' hi norm
  have choose (π : Equiv.Perm (Fin n)) (j : Fin n) :
      j ∈ submodular_sign_sweep f π ↔ 0 < arrivalWeight F π j := by
    rw [wt_sel]
    unfold arrivalWeight marg F
    rw [← sub_div, div_pos_iff_of_pos_right hp]
  let A (π : Equiv.Perm (Fin n)) := f (submodular_sign_sweep f π)
  have z := sign_sweep_tagged_guarantee h (fun ω => submodular_sign_sweep f (order ω))
    (fun ω j => choose (order ω) j)
  change gridTarget ≤ 𝔼 ω : Outcome n gridSize, A (order ω) / H at z
  rw [← expect_div, uniform_order_factorial (by norm_num [gridSize])] at z
  exact (le_div_iff₀ hp).mp z

end
end SSCore

theorem not_op_4635_sign_sweep_sqrt_two_sub_one_tight :
    ¬ (∀ c : ℝ, Real.sqrt 2 - 1 < c →
      ∃ (n : ℕ) (f : Finset (Fin n) → ℝ),
        (∀ S, 0 ≤ f S) ∧ is_submodular f ∧ (∃ S, 0 < f S) ∧
        ((∑ π : Equiv.Perm (Fin n), f (submodular_sign_sweep f π)) / (Nat.factorial n : ℝ)) <
          c * Finset.univ.sup' Finset.univ_nonempty f) := by
  intro proposed
  obtain ⟨n,f,lo,hf,pos,lt⟩ := proposed SSGrid.gridTarget SSGrid.gridTarget_strict
  exact lt.not_ge (SSCore.guarantee f hf lo pos)
