import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CommandCostBound
import AFTD.Kb.Tcs.Ks2CountAllQuery
import AFTD.Kb.Tcs.Ks2CountScan
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ks2_counter_output_tm2

Topic: np_completeness   Node: 674d8c16ad9f

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

A concrete five-stack Boolean Turing machine computes the expand-and-emit unary counter transduction in at most 10 times the square of the input length plus one, with the plus one inside the square. The output is in forward order and all work stacks are empty at termination.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_count_reverse_end (z : List Bool) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl true))) ([]) ([]) (z) (0) (0)) = some (ks2_count_cfg none ([]) ([]) (z) (0) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_reverse_more (b : Bool) (y z : List Bool) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl true))) ([]) (b::y) (z) (0) (0)) = some (ks2_count_cfg (some (.inl (.inl true))) ([]) (y) (b::z) (0) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_reverse_run (y z : List Bool) :
    ks2_count_tick^[y.length+1] (some (ks2_count_cfg (some (.inl (.inl true))) [] y z 0 0)) =
    some (ks2_count_cfg none [] [] (y.reverse++z) 0 0) := by
  induction y generalizing z with
  | nil => exact ks2_count_reverse_end z
  | cons b y ih =>
    change ks2_count_tick^[(y.length+1)+1] _ = _
    rw [Function.iterate_succ_apply]
    simp only [ks2_count_tick, Option.bind_some, ks2_count_reverse_more]
    simpa [List.reverse_cons, List.append_assoc] using ih (b::z)

def ks2_counter_output (x : List Bool) : List Bool := ks2_expand_commands 0 (ks2_read_commands x)

theorem ks2_read_commands_length (xs : List Bool) : (ks2_read_commands xs).length ≤ xs.length := by
  induction xs using ks2_read_commands.induct <;> simp [ks2_read_commands] <;> omega

theorem ks2_counter_output_tm2 :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id ks2_counter_output) := by
  refine ⟨{ tm := ks2_count_machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 10 * (Polynomial.X + 1)^2
            outputsFun := ?_ }⟩
  intro x
  let cmds := ks2_read_commands x
  let r := ks2_counter_output x
  have hin : Turing.initList ks2_count_machine x =
      ks2_count_cfg (some (.inl (.inl false))) x [] [] 0 0 := by
    unfold Turing.initList ks2_count_cfg
    congr 1
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl
  have ho : Turing.haltList ks2_count_machine r = ks2_count_cfg none [] [] r 0 0 := by
    unfold Turing.haltList ks2_count_cfg
    congr 1
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl
  refine {steps := (r.length+1)+ks2_command_steps 0 cmds, evals_in_steps := ?_, steps_le_m := ?_}
  · change ks2_count_tick^[(r.length+1)+ks2_command_steps 0 cmds]
      (some (Turing.initList ks2_count_machine (x.map id))) = some (Turing.haltList ks2_count_machine (r.map id))
    erw [List.map_id (l := x), List.map_id (l := r), hin, ho, Function.iterate_add_apply, ks2_count_scan]
    simpa [r, ks2_counter_output, cmds] using ks2_count_reverse_run r.reverse []
  · have hl : cmds.length ≤ x.length := ks2_read_commands_length x
    have hb := ks2_command_cost_bound 0 cmds
    change ks2_command_steps 0 cmds + r.length + 1 ≤ _ at hb
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, id_eq]
    have h2 := Nat.mul_le_mul hl hl
    nlinarith
