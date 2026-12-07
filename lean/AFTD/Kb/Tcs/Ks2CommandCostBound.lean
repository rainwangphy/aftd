import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ks2_command_cost_bound

Topic: np_completeness   Node: 1e07ce68b3e4

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

The cost of a stream of unary-counter increment, literal-bit, and repeated-bit-pair commands, including its output length and cleanup, is bounded by an explicit quadratic polynomial in the input length and initial counter.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_bit_run (n : ℕ) (b : Bool) : List Bool :=
  (List.replicate n [true,b]).flatten

theorem ks2_bit_run_succ (n : ℕ) (b : Bool) :
    ks2_bit_run (n+1) b = true :: b :: ks2_bit_run n b := by
  simp [ks2_bit_run, List.replicate_succ]

theorem ks2_bit_run_length (n : ℕ) (b : Bool) : (ks2_bit_run n b).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ks2_bit_run_succ, ih]; omega

abbrev ks2_count_command := Option (Bool ⊕ Bool)

def ks2_command_steps : ℕ → List ks2_count_command → ℕ
  | n, [] => n+2
  | n, none::xs => ks2_command_steps (n+1) xs + 1
  | n, some (.inl _)::xs => ks2_command_steps n xs + 1
  | n, some (.inr _)::xs => ks2_command_steps n xs + (2*n+3)

def ks2_expand_commands : ℕ → List ks2_count_command → List Bool
  | _, [] => []
  | n, none::xs => ks2_expand_commands (n+1) xs
  | n, some (.inl b)::xs => b :: ks2_expand_commands n xs
  | n, some (.inr b)::xs => ks2_bit_run n b ++ ks2_expand_commands n xs

theorem ks2_command_cost_bound (n : ℕ) (xs : List ks2_count_command) :
    ks2_command_steps n xs + (ks2_expand_commands n xs).length + 1 ≤
      (4*(n+xs.length)+4)*xs.length + (n+xs.length) + 3 := by
  induction xs generalizing n with
  | nil => simp [ks2_command_steps,ks2_expand_commands]
  | cons a xs ih =>
    have h₀ := ih n
    have h₁ := ih (n+1)
    rcases a with _ | (b | b) <;>
      simp only [ks2_expand_commands, ks2_command_steps, List.length_cons,
        List.length_append, ks2_bit_run_length] <;> nlinarith
