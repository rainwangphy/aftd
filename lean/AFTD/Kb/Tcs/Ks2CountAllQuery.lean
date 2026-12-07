import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CommandCostBound

/-!
# ks2_count_all_query

Topic: np_completeness   Node: 726366facdf7

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

The explicit five-stack Boolean machine consumes a repeat command and emits the two-bit pattern with the selected Boolean second bit once per unit of the counter. It recovers the original counter using a scratch stack and takes exactly twice the counter plus three machine steps.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
abbrev ks2_count_label := (Bool ⊕ Unit) ⊕ Option Bool

abbrev ks2_count_port := Option (Bool × Bool)

abbrev ks2_count_state := Bool × Bool × Option Bool

abbrev ks2_count_stmt := Turing.TM2.Stmt (fun _ : ks2_count_port => Bool) ks2_count_label ks2_count_state

def ks2_count_jump (l : ks2_count_label) : ks2_count_stmt :=
  .load (fun _ => (false,false,none)) (.goto (fun _ => l))

def ks2_count_program : ks2_count_label → ks2_count_stmt
  | .inl (.inl false) =>
    .pop none (fun _ x => (x.getD false,false,none)) <|
    .pop none (fun v x => (v.1,x.getD false,none)) <|
    .pop none (fun v x => (v.1,v.2.1,x)) <|
    .branch (fun v => v.2.2.isSome)
      (.branch (fun v => v.1)
        (.branch (fun v => v.2.2.getD false) (ks2_count_jump (.inr (some true))) (ks2_count_jump (.inr (some false))))
        (.branch (fun v => v.2.1)
          (.push (some (false,false)) (fun v => v.2.2.getD false) (ks2_count_jump (.inl (.inl false))))
          (.push (some (true,false)) (fun _ => true) (ks2_count_jump (.inl (.inl false))))))
      (ks2_count_jump (.inl (.inr ())))
  | .inr (some b) =>
    .pop (some (true,false)) (fun _ x => (false,false,x)) <|
    .branch (fun v => v.2.2.isSome)
      (.push (some (true,true)) (fun _ => true) <|
       .push (some (false,false)) (fun _ => true) <|
       .push (some (false,false)) (fun _ => b) (ks2_count_jump (.inr (some b))))
      (ks2_count_jump (.inr none))
  | .inr none =>
    .pop (some (true,true)) (fun _ x => (false,false,x)) <|
    .branch (fun v => v.2.2.isSome)
      (.push (some (true,false)) (fun _ => true) (ks2_count_jump (.inr none)))
      (ks2_count_jump (.inl (.inl false)))
  | .inl (.inr _) =>
    .pop (some (true,false)) (fun _ x => (false,false,x)) <|
    .branch (fun v => v.2.2.isSome) (ks2_count_jump (.inl (.inr ()))) (ks2_count_jump (.inl (.inl true)))
  | .inl (.inl true) =>
    .pop (some (false,false)) (fun _ x => (false,false,x)) <|
    .branch (fun v => v.2.2.isSome)
      (.push (some (false,true)) (fun v => v.2.2.getD false) (ks2_count_jump (.inl (.inl true))))
      (.load (fun _ => (false,false,none)) .halt)

def ks2_count_machine : Turing.FinTM2 where
  K := ks2_count_port
  k₀ := none
  k₁ := some (false,true)
  Γ _ := Bool
  Λ := ks2_count_label
  main := .inl (.inl false)
  σ := ks2_count_state
  initialState := (false,false,none)
  m := ks2_count_program

def ks2_count_stacks (x y z : List Bool) (n t : ℕ) : ks2_count_port → List Bool
  | none => x
  | some (false,false) => y
  | some (false,true) => z
  | some (true,false) => List.replicate n true
  | some (true,true) => List.replicate t true

def ks2_count_cfg (l : Option ks2_count_label) (x y z : List Bool) (n t : ℕ) : ks2_count_machine.Cfg :=
  ⟨l,(false,false,none),ks2_count_stacks x y z n t⟩

theorem ks2_count_query (b c : Bool) (x y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inl (.inl false))) (true::c::b::x) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inr (some b))) (x) (y) ([]) (n) (0)) := by
  cases b <;> cases c
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_query_end (b : Bool) (x y : List Bool) (t : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inr (some b))) (x) (y) ([]) (0) (t)) = some (ks2_count_cfg (some (.inr none)) (x) (y) ([]) (0) (t)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_query_more (b : Bool) (x y : List Bool) (n t : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inr (some b))) (x) (y) ([]) (n+1) (t)) = some (ks2_count_cfg (some (.inr (some b))) (x) (b::true::y) ([]) (n) (t+1)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

def ks2_count_tick : Option ks2_count_machine.Cfg → Option ks2_count_machine.Cfg :=
  fun x => x.bind ks2_count_machine.step

theorem ks2_count_query_run (b : Bool) (x y : List Bool) (n t : ℕ) :
    ks2_count_tick^[n+1] (some (ks2_count_cfg (some (.inr (some b))) x y [] n t)) =
    some (ks2_count_cfg (some (.inr none)) x ((ks2_bit_run n b).reverse++y) [] 0 (t+n)) := by
  induction n generalizing t y with
  | zero => exact ks2_count_query_end b x y t
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [ks2_count_tick, Option.bind_some, ks2_count_query_more]
    simpa only [ks2_bit_run_succ, List.reverse_cons, List.append_assoc, List.singleton_append,List.cons_append,List.nil_append, Nat.succ_add, Nat.add_succ] using
      ih (b::true::y) (t+1)

theorem ks2_count_restore_end (x y : List Bool) (n : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inr none)) (x) (y) ([]) (n) (0)) = some (ks2_count_cfg (some (.inl (.inl false))) (x) (y) ([]) (n) (0)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_restore_more (x y : List Bool) (n t : ℕ) :
    ks2_count_machine.step (ks2_count_cfg (some (.inr none)) (x) (y) ([]) (n) (t+1)) = some (ks2_count_cfg (some (.inr none)) (x) (y) ([]) (n+1) (t)) := by
  all_goals
    apply congrArg some
    apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
    funext k
    rcases k with _ | ⟨u,v⟩
    · rfl
    · cases u <;> cases v <;> rfl

theorem ks2_count_restore_run (x y : List Bool) (n t : ℕ) :
    ks2_count_tick^[t+1] (some (ks2_count_cfg (some (.inr none)) x y [] n t)) =
    some (ks2_count_cfg (some (.inl (.inl false))) x y [] (n+t) 0) := by
  induction t generalizing n with
  | zero => exact ks2_count_restore_end x y n
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    simp only [ks2_count_tick, Option.bind_some, ks2_count_restore_more]
    simpa only [Nat.succ_add, Nat.add_succ] using ih (n+1)

theorem ks2_count_all_query (b c : Bool) (x y : List Bool) (n : ℕ) :
    ks2_count_tick^[2*n+3] (some (ks2_count_cfg (some (.inl (.inl false))) (true::c::b::x) y [] n 0)) =
    some (ks2_count_cfg (some (.inl (.inl false))) x ((ks2_bit_run n b).reverse ++ y) [] n 0) := by
  rw [show 2*n+3 = ((n+1)+(n+1))+1 by omega, Function.iterate_succ_apply]
  simp only [ks2_count_tick, Option.bind_some, ks2_count_query]
  rw [Function.iterate_add_apply]
  change ks2_count_tick^[n+1] (ks2_count_tick^[n+1] _) = _
  rw [ks2_count_query_run, Nat.zero_add, ks2_count_restore_run, Nat.zero_add]
