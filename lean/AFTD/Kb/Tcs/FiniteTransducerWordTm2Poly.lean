import AFTD.Prelude

/-!
# finite_transducer_word_tm2_poly

Topic: np_completeness   Node: a576dfad5801

Provenance: helper lemma. Polynomial transducer lemma for the finite phase reduction in OP-2182, arXiv:2611.27740, Section 4; concrete TM2 semantics from Mathlib.

For finite input alphabet A with a default symbol and finite state space Q, any sequential transducer with next-state table Q × A → Q and finite bitword emission table Q × A → List Bool, started at q₀, computes its full output in polynomial time in the concrete multitape stack machine model. The machine reads each input symbol once, stores its output in reverse and copies it onto the output stack at the end.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def finite_transducer_word {A Q : Type} (next : Q → A → Q) (out : Q → A → List Bool) :
    Q → List A → List Bool
  | _, [] => []
  | q, a::xs => out q a ++ finite_transducer_word next out (next q a) xs

theorem finite_transducer_word_length {A Q : Type} (next : Q → A → Q) (out : Q → A → List Bool)
    (C : ℕ) (hC : ∀ q a, (out q a).length ≤ C) (q : Q) (x : List A) :
    (finite_transducer_word next out q x).length ≤ C*x.length := by
  induction x generalizing q with
  | nil => simp [finite_transducer_word]
  | cons a x ih =>
    simpa [finite_transducer_word, Nat.mul_add, add_comm] using add_le_add (hC q a) (ih (next q a))

abbrev ft_label (A Q : Type) := (Q ⊕ (Q × A)) ⊕ Unit

def ft_stack_alphabet (A : Type) : Option Bool → Type
  | none => A
  | some _ => Bool

abbrev ft_state (A : Type) := Option A × Option Bool

abbrev ft_statement (A Q : Type) :=
  Turing.TM2.Stmt (ft_stack_alphabet A) (ft_label A Q) (ft_state A)

def ft_push_word {A Q : Type} : List Bool → ft_statement A Q → ft_statement A Q
  | [], rest => rest
  | a::xs, rest => .push (some false) (fun _ => a) (ft_push_word xs rest)

def ft_program {A Q : Type} [Inhabited A] (next : Q → A → Q) (out : Q → A → List Bool) :
    ft_label A Q → ft_statement A Q
  | .inl (.inl q) => .pop none (fun _ a => (a,none)) <|
      .branch (fun v => v.1.isSome)
        (.goto (fun v => .inl (.inr (q, v.1.getD default))))
        (.load (fun _ => (none,none)) (.goto (fun _ => .inr ())))
  | .inl (.inr (q,a)) => ft_push_word (out q a)
      (.load (fun _ => (none,none)) (.goto (fun _ => .inl (.inl (next q a)))))
  | .inr _ => .pop (some false) (fun _ b => (none,b)) <|
      .branch (fun v => v.2.isSome)
        (.push (some true) (fun v => v.2.getD false)
          (.load (fun _ => (none,none)) (.goto (fun _ => .inr ()))))
        (.load (fun _ => (none,none)) .halt)

def ft_machine {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) : Turing.FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := some true
  Γ := ft_stack_alphabet A
  Λ := ft_label A Q
  main := .inl (.inl q₀)
  σ := ft_state A
  initialState := (none,none)
  m := ft_program next out
  Γk₀Fin := inferInstanceAs (Fintype A)

def ft_stacks {A : Type} (x : List A) (y z : List Bool) :
    (k : Option Bool) → List (ft_stack_alphabet A k)
  | none => x
  | some false => y
  | some true => z

def ft_cfg {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q)
    (l : Option (ft_label A Q)) (s : ft_state A) (x : List A) (y z : List Bool) :
    (ft_machine next out q₀).Cfg := ⟨l, s, ft_stacks x y z⟩

theorem ft_final {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) (z : List Bool) :
    Turing.haltList (ft_machine next out q₀) z = ft_cfg next out q₀ none (none,none) [] [] z := by
  unfold Turing.haltList ft_cfg
  congr 1
  funext i
  rcases i with _ | b
  · rfl
  · cases b <;> rfl

theorem ft_initial {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) (x : List A) :
    Turing.initList (ft_machine next out q₀) x =
      ft_cfg next out q₀ (some (.inl (.inl q₀))) (none,none) x [] [] := by
  unfold Turing.initList ft_cfg
  congr 1
  funext i
  rcases i with _ | b
  · rfl
  · cases b <;> rfl

theorem ft_stacks_temp {A : Type} (x : List A) (y y' z : List Bool) :
    Function.update (ft_stacks x y z) (some false) y' = ft_stacks x y' z := by
  funext i
  rcases i with _ | b
  · simp [ft_stacks, Function.update] <;> rfl
  · cases b <;> simp [ft_stacks, Function.update] <;> rfl

theorem ft_push_word_aux {A Q : Type} (w : List Bool) (c : ft_statement A Q)
    (s : ft_state A) (x : List A) (y z : List Bool) :
    Turing.TM2.stepAux (ft_push_word w c) s (ft_stacks x y z) =
      Turing.TM2.stepAux c s (ft_stacks x (w.reverse ++ y) z) := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    simp only [ft_push_word, Turing.TM2.stepAux, ft_stacks_temp, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    have hh := ft_stacks_temp x y (a::y) z
    exact (congrArg (Turing.TM2.stepAux (ft_push_word w c) s) hh).trans (ih (a::y))

theorem ft_machine_emit {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ q : Q)
    (a : A) (x : List A) (y : List Bool) :
    (ft_machine next out q₀).step (ft_cfg next out q₀ (some (.inl (.inr (q,a)))) (some a,none) x y []) =
      some (ft_cfg next out q₀ (some (.inl (.inl (next q a)))) (none,none) x ((out q a).reverse ++ y) []) := by
  change some (Turing.TM2.stepAux (ft_push_word (out q a) _) _ (ft_stacks x y [])) = _
  rw [ft_push_word_aux]
  rfl

theorem ft_stacks_input {A : Type} (x x' : List A) (y z : List Bool) :
    Function.update (ft_stacks x y z) none x' = ft_stacks x' y z := by
  funext i
  rcases i with _ | b
  · simp [ft_stacks, Function.update] <;> rfl
  · cases b <;> simp [ft_stacks, Function.update] <;> rfl

theorem ft_machine_end_read {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ q : Q) (y : List Bool) :
    (ft_machine next out q₀).step (ft_cfg next out q₀ (some (.inl (.inl q))) (none,none) [] y []) =
      some (ft_cfg next out q₀ (some (.inr ())) (none,none) [] y []) := by
  change some (Turing.TM2.stepAux (ft_program next out (.inl (.inl q))) _ _) = _
  simp only [ft_program, Turing.TM2.stepAux, ft_stacks, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false]
  congr 1
  exact congrArg (fun S => Turing.TM2.Cfg.mk _ _ S) (ft_stacks_input ([] : List A) [] y [])

theorem ft_machine_read {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ q : Q)
    (a : A) (x : List A) (y : List Bool) :
    (ft_machine next out q₀).step (ft_cfg next out q₀ (some (.inl (.inl q))) (none,none) (a::x) y []) =
      some (ft_cfg next out q₀ (some (.inl (.inr (q,a)))) (some a,none) x y []) := by
  change some (Turing.TM2.stepAux (ft_program next out (.inl (.inl q))) _ _) = _
  simp only [ft_program, Turing.TM2.stepAux, ft_stacks, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Option.getD_some]
  congr 1
  exact congrArg (fun S => Turing.TM2.Cfg.mk _ _ S) (ft_stacks_input (a::x) x y [])

def ft_tick {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) :
    Option (ft_machine next out q₀).Cfg → Option (ft_machine next out q₀).Cfg :=
  fun x => x.bind (ft_machine next out q₀).step

theorem ft_read_run {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ q : Q) (x : List A) (y : List Bool) :
    (ft_tick next out q₀)^[2*x.length+1]
      (some (ft_cfg next out q₀ (some (.inl (.inl q))) (none,none) x y [])) =
    some (ft_cfg next out q₀ (some (.inr ())) (none,none) []
      ((finite_transducer_word next out q x).reverse ++ y) []) := by
  induction x generalizing q y with
  | nil => exact ft_machine_end_read next out q₀ q y
  | cons a x ih =>
    have hlen : 2*(a::x).length+1 = (2*x.length+1+1)+1 := by simp; omega
    rw [hlen, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [ft_tick, Option.bind_some, ft_machine_read, ft_machine_emit]
    simpa [finite_transducer_word, List.reverse_append, List.append_assoc] using
      ih (next q a) ((out q a).reverse ++ y)

theorem ft_machine_halt {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) (z : List Bool) :
    (ft_machine next out q₀).step (ft_cfg next out q₀ (some (.inr ())) (none,none) [] [] z) =
      some (ft_cfg next out q₀ none (none,none) [] [] z) := by
  change some (Turing.TM2.stepAux (ft_program next out (.inr ())) _ _) = _
  simp only [ft_program, Turing.TM2.stepAux, ft_stacks, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false]
  congr 1
  exact congrArg (fun S => Turing.TM2.Cfg.mk _ _ S) (ft_stacks_temp ([] : List A) [] [] z)

theorem ft_machine_pop {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) (b : Bool) (y z : List Bool) :
    (ft_machine next out q₀).step (ft_cfg next out q₀ (some (.inr ())) (none,none) [] (b::y) z) =
      some (ft_cfg next out q₀ (some (.inr ())) (none,none) [] y (b::z)) := by
  change some (Turing.TM2.stepAux (ft_program next out (.inr ())) _ _) = _
  simp only [ft_program, Turing.TM2.stepAux, ft_stacks, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Option.getD_some]
  congr 1
  apply congrArg (fun S => Turing.TM2.Cfg.mk _ _ S)
  funext k
  rcases k with _ | c
  · rfl
  · cases c <;> rfl

theorem ft_reverse_run {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) (y z : List Bool) :
    (ft_tick next out q₀)^[y.length+1]
      (some (ft_cfg next out q₀ (some (.inr ())) (none,none) [] y z)) =
      some (ft_cfg next out q₀ none (none,none) [] [] (y.reverse ++ z)) := by
  induction y generalizing z with
  | nil => exact ft_machine_halt next out q₀ z
  | cons b y ih =>
    change (ft_tick next out q₀)^[(y.length+1)+1] _ = _
    rw [Function.iterate_succ_apply]
    simp only [ft_tick, Option.bind_some, ft_machine_pop]
    simpa [List.reverse_cons, List.append_assoc] using ih (b::z)

theorem finite_transducer_word_tm2_poly {A Q : Type} [Fintype A] [Fintype Q] [Inhabited A]
    (next : Q → A → Q) (out : Q → A → List Bool) (q₀ : Q) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List A → List A) (id : List Bool → List Bool)
      (finite_transducer_word next out q₀)) := by
  classical
  let C := Finset.univ.sup (fun qa : Q × A => (out qa.1 qa.2).length)
  have hC (q : Q) (a : A) : (out q a).length ≤ C :=
    Finset.le_sup (f := fun qa : Q × A => (out qa.1 qa.2).length) (Finset.mem_univ (q,a))
  refine ⟨{ tm := ft_machine next out q₀
            inputAlphabet := Equiv.refl A
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C (C+2) * Polynomial.X + Polynomial.C 2
            outputsFun := ?_ }⟩
  intro x
  let R := finite_transducer_word next out q₀ x
  refine {steps := (R.length+1) + (2*x.length+1), evals_in_steps := ?_, steps_le_m := ?_}
  · change (ft_tick next out q₀)^[(R.length+1)+(2*x.length+1)] (some (Turing.initList _ (x.map id))) =
      some (Turing.haltList _ (R.map id))
    erw [List.map_id (l := x), List.map_id (l := R), ft_initial, ft_final, Function.iterate_add_apply, ft_read_run]
    simpa [R] using ft_reverse_run next out q₀ R.reverse []
  · have hlen := finite_transducer_word_length next out C hC q₀ x
    change R.length ≤ C * x.length at hlen
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, id_eq, add_mul]
    omega
