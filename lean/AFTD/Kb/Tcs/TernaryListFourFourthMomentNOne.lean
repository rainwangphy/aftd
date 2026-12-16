import AFTD.Prelude
import AFTD.Kb.Tcs.TernaryBinaryFourthMoment
import AFTD.Kb.Tcs.TrifferentFourthMomentLe
import AFTD.Kb.Tcs.IsTrifferentCode
import AFTD.Kb.Tcs.TrifferentIsBad
import AFTD.Kb.Tcs.C

/-!
# ternary_list_four_fourth_moment_n_one

Topic: information   Node: 22f562f9171e

Provenance: original. Related work: folklore

For every ternary code $C$ of length 1 and every real weight function $a$, the binary fourth moment of $a$ on $C$ is at most $10 \left(\sum_{x \in C} a(x)^2\right)^2$.
-/

lemma ternary_list_four_fourth_moment_n_one_is_trifferent (C : Finset (Fin 1 → Fin 3)) :
    IsTrifferentCode C := by
  intro x hx y hy z hz hxy hyz hxz h_bad
  have h0 := h_bad 0
  have hxy0 : x 0 ≠ y 0 := by
    intro h
    apply hxy
    funext i
    rw [Subsingleton.elim i 0, h]
  have hyz0 : y 0 ≠ z 0 := by
    intro h
    apply hyz
    funext i
    rw [Subsingleton.elim i 0, h]
  have hxz0 : x 0 ≠ z 0 := by
    intro h
    apply hxz
    funext i
    rw [Subsingleton.elim i 0, h]
  revert h0 hxy0 hyz0 hxz0
  generalize x 0 = a, y 0 = b, z 0 = c
  revert a b c
  decide

/-- In dimension 1, the binary fourth moment is at most 10 times the squared L2 norm. -/
theorem ternary_list_four_fourth_moment_n_one (C : Finset (Fin 1 → Fin 3))
    (a : (Fin 1 → Fin 3) → ℝ) :
    ternary_binary_fourth_moment C a ≤ 10 * (∑ x ∈ C, (a x) ^ 2) ^ 2 := by
  have h1 := trifferent_fourth_moment_le (ternary_list_four_fourth_moment_n_one_is_trifferent C) a
  refine h1.trans ?_
  have hsq : 0 ≤ (∑ x ∈ C, a x ^ 2) ^ 2 := sq_nonneg _
  nlinarith
