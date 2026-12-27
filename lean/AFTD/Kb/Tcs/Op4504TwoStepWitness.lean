import AFTD.Prelude
import AFTD.Kb.Tcs.LinePcTspInstance

/-!
# op4504_two_step_witness

Topic: online_algorithms   Node: 1f8b677821b6

Provenance: helper lemma. step towards op4504_partial_lower_bound_four_thirds

A concrete 2-request Prophet PC-TSP instance on the line metric with depot at 0 and requests at location 1: request 0 arrives deterministically with penalty 1, and request 1 arrives with probability 1/2 with penalty 2.
-/

/-- Concrete 2-request witness instance on the line metric achieving competitive ratio 4/3. -/
noncomputable def op4504_two_step_witness : LinePcTspInstance where
  n := 2
  V := Bool
  fintypeV := inferInstance
  decEqV := inferInstance
  loc := fun _ => 1
  w := fun b => if b then 2 else 1
  w_nonneg := fun b => by cases b <;> norm_num
  pmf := fun i o =>
    match i, o with
    | 0, some false => 1
    | 0, _ => 0
    | 1, none => 1 / 2
    | 1, some true => 1 / 2
    | 1, _ => 0
  pmf_nonneg := by
    intro i o
    fin_cases i <;> rcases o with _ | (_ | _) <;> norm_num
  pmf_sum := by
    intro i
    fin_cases i
    · rw [Fintype.sum_option, Fintype.sum_bool]; norm_num
    · rw [Fintype.sum_option, Fintype.sum_bool]; norm_num
