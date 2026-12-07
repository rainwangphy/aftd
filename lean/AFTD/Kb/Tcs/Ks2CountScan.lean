import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CommandCostBound
import AFTD.Kb.Tcs.Ks2CountAllQuery
import AFTD.Kb.Tcs.C

/-!
# ks2_count_scan

Topic: np_completeness   Node: 18d2b16600fd

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

The explicit Boolean stack machine reads a stream of three-bit commands and accumulates exactly the reverse of their expanded output. The final cleanup clears its unary counter. Its iteration count is the recursively defined command cost, including incomplete trailing commands.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_count_advance (b : Bool) (x y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) (false::false::b::x) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inl (.inl false))) (x) (y) ([]) (n+1) (0)) := by
  cases b
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_clear_end (y : List Bool) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inr ()))) ([]) (y) ([]) (0) (0)) = some (ks2_count_cfg (some (.inl (.inl true))) ([]) (y) ([]) (0) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_clear_more (y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inr ()))) ([]) (y) ([]) (n+1) (0)) = some (ks2_count_cfg (some (.inl (.inr ()))) ([]) (y) ([]) (n) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_clear_run (y : List Bool) (n : ℕ) :
    ks2_count_tick^[n+1] (some (ks2_count_cfg (some (.inl (.inr ()))) [] y [] n 0)) =
    some (ks2_count_cfg (some (.inl (.inl true))) [] y [] 0 0) := by
  induction n with
  | zero => exact ks2_count_clear_end y
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa only [ks2_count_tick, Option.bind_some, ks2_count_clear_more] using ih

theorem ks2_count_empty (y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) ([]) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inl (.inr ()))) ([]) (y) ([]) (n) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_literal (b : Bool) (x y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) (false::true::b::x) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inl (.inl false))) (x) (b::y) ([]) (n) (0)) := by
  cases b
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_short_one (a : Bool) (y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) ([a]) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inl (.inr ()))) ([]) (y) ([]) (n) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_short_two (a b : Bool) (y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) ([a,b]) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inl (.inr ()))) ([]) (y) ([]) (n) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

def ks2_read_commands : List Bool → List ks2_count_command
  | a::b::c::xs => (if a then some (.inr c) else if b then some (.inl c) else none) :: ks2_read_commands xs
  | _ => []

theorem ks2_count_scan (x y : List Bool) (n : ℕ) :
    ks2_count_tick^[ks2_command_steps n (ks2_read_commands x)]
      (some (ks2_count_cfg (some (.inl (.inl false))) x y [] n 0)) =
    some (ks2_count_cfg (some (.inl (.inl true))) []
      ((ks2_expand_commands n (ks2_read_commands x)).reverse ++ y) [] 0 0) := by
  induction x using ks2_read_commands.induct generalizing y n with
  | case1 a b c x ih =>
    cases a with
    | false =>
      cases b with
      | false =>
        simp only [ks2_read_commands, Bool.false_eq_true, if_false, ks2_command_steps,
          ks2_expand_commands, Function.iterate_succ_apply]
        simpa only [ks2_count_tick, Option.bind_some, ks2_count_advance] using ih y (n+1)
      | true =>
        simp only [ks2_read_commands, Bool.false_eq_true, if_false, if_true, ks2_command_steps,
          ks2_expand_commands, Function.iterate_succ_apply]
        simp only [ks2_count_tick, Option.bind_some, ks2_count_literal]
        simpa [List.reverse_cons, List.append_assoc] using ih (c::y) n
    | true =>
      simp only [ks2_read_commands, if_true, ks2_command_steps, ks2_expand_commands]
      rw [Function.iterate_add_apply, ks2_count_all_query]
      simpa [List.reverse_append, List.append_assoc] using ih ((ks2_bit_run n c).reverse++y) n
  | case2 xs h =>
    have hlen : xs.length < 3 := by
      cases xs with
      | nil => simp
      | cons a xs =>
        cases xs with
        | nil => simp
        | cons b xs =>
          cases xs with
          | nil => simp
          | cons c xs => exact (h a b c xs rfl).elim
    have key : ks2_read_commands xs = [] ∧
      ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) xs y [] n 0) =
        some (ks2_count_cfg (some (.inl (.inr ()))) [] y [] n 0) := by
      cases xs with
      | nil => exact ⟨rfl,ks2_count_empty y n⟩
      | cons a xs =>
        cases xs with
        | nil => exact ⟨rfl,ks2_count_short_one a y n⟩
        | cons b xs =>
          cases xs with
          | nil => exact ⟨rfl,ks2_count_short_two a b y n⟩
          | cons c xs => exact (h a b c xs rfl).elim
    rw [key.1]
    change ks2_count_tick^[(n+1)+1] _ = _
    rw [Function.iterate_succ_apply]
    simp only [ks2_count_tick, Option.bind_some, key.2]
    exact ks2_count_clear_run y n
