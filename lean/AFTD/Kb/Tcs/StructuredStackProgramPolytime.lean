import AFTD.Prelude

/-!
# structured_stack_program_polytime

Topic: np_completeness   Node: c96e31af8775

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740 Section 4. Formal polynomial time reduction in the binary input model.

A structured Boolean stack program on finitely many stacks that realizes a word function with only its output stack occupied at termination and a polynomial bound on its execution cost gives a TM2 polynomial-time computation of that function.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
inductive KStackCode (K : Type)
  | nop
  | push (k : K) (b : Bool)
  | pop (k : K)
  | seq (p q : KStackCode K)
  | test (k : K) (empty zero one : KStackCode K)
  | loop (k : K) (p : KStackCode K)

abbrev KStacks (K : Type) := K → List Bool

def kstackPut {K : Type} [DecidableEq K] (s : KStacks K) (k : K) (v : List Bool) : KStacks K :=
  Function.update s k v

def kstackBranch {A : Type} (z f t : A) : Option Bool → A
  | none => z
  | some false => f
  | some true => t

inductive KStackRun {K : Type} [DecidableEq K] : KStackCode K → KStacks K → KStacks K → ℕ → Prop
  | nop (s) : KStackRun .nop s s 1
  | push (s k b) : KStackRun (.push k b) s (kstackPut s k (b :: s k)) 1
  | pop (s k) : KStackRun (.pop k) s (kstackPut s k (s k).tail) 1
  | seq {p q s t u i j} : KStackRun p s t i → KStackRun q t u j → KStackRun (.seq p q) s u (j+i)
  | test {k e f a s t i} : KStackRun (kstackBranch e f a (s k).head?) s t i →
      KStackRun (.test k e f a) s t (i+1)
  | done {k p s} : s k = [] → KStackRun (.loop k p) s s 1
  | more {k p s t u i j} : s k ≠ [] → KStackRun p s t i → KStackRun (.loop k p) t u j →
      KStackRun (.loop k p) s u ((j+i)+1)

def kstackPC {K : Type} : KStackCode K → Type
  | .nop | .push _ _ | .pop _ => Unit
  | .seq p q => kstackPC p ⊕ kstackPC q
  | .test _ e f t => Unit ⊕ (kstackPC e ⊕ (kstackPC f ⊕ kstackPC t))
  | .loop _ p => Unit ⊕ kstackPC p

noncomputable def kstackPCFinite {K : Type} (p : KStackCode K) : Fintype (kstackPC p) := by
  induction p with
  | nop | push | pop => exact inferInstanceAs (Fintype Unit)
  | seq p q P Q =>
    letI := P
    letI := Q
    exact inferInstanceAs (Fintype (kstackPC p ⊕ kstackPC q))
  | test k e f t E F T =>
    letI := E
    letI := F
    letI := T
    exact inferInstanceAs (Fintype (Unit ⊕ (kstackPC e ⊕ (kstackPC f ⊕ kstackPC t))))
  | loop k p P =>
    letI := P
    exact inferInstanceAs (Fintype (Unit ⊕ kstackPC p))

def kstackStart {K : Type} : (p : KStackCode K) → kstackPC p
  | .nop | .push _ _ | .pop _ => ()
  | .seq p _ => .inl (kstackStart p)
  | .test .. | .loop .. => .inl ()

abbrev KStackStmt (K L : Type) := Turing.TM2.Stmt (fun _ : K => Bool) L (Option Bool)

def kstackJump {K L : Type} (l : L) : KStackStmt K L :=
  .load (fun _ => none) (.goto (fun _ => l))

def kstackTest {K L : Type} (k : K) (next : Option Bool → L) : KStackStmt K L :=
  .peek k (fun _ x => x) <| .branch (fun s => s.isSome)
    (.branch (fun s => s.getD false) (kstackJump (next (some true))) (kstackJump (next (some false))))
    (kstackJump (next none))

def kstackCompile {K L : Type} : (p : KStackCode K) → (kstackPC p → L) → L → kstackPC p → KStackStmt K L
  | .nop, _, stop, _ => kstackJump stop
  | .push k b, _, stop, _ => .push k (fun _ => b) (kstackJump stop)
  | .pop k, _, stop, _ => .pop k (fun _ _ => none) (kstackJump stop)
  | .seq p q, loc, stop, .inl i => kstackCompile p (loc ∘ Sum.inl) (loc (.inr (kstackStart q))) i
  | .seq p q, loc, stop, .inr i => kstackCompile q (loc ∘ Sum.inr) stop i
  | .test k e f t, loc, _, .inl _ => kstackTest k (kstackBranch (loc (.inr (.inl (kstackStart e))))
      (loc (.inr (.inr (.inl (kstackStart f))))) (loc (.inr (.inr (.inr (kstackStart t))))))
  | .test _ e _ _, loc, stop, .inr (.inl i) => kstackCompile e (fun x => loc (.inr (.inl x))) stop i
  | .test _ _ f _, loc, stop, .inr (.inr (.inl i)) => kstackCompile f (fun x => loc (.inr (.inr (.inl x)))) stop i
  | .test _ _ _ t, loc, stop, .inr (.inr (.inr i)) => kstackCompile t (fun x => loc (.inr (.inr (.inr x)))) stop i
  | .loop k p, loc, stop, .inl _ =>
    kstackTest k (fun x => if x.isSome then loc (.inr (kstackStart p)) else stop)
  | .loop _ p, loc, _, .inr i => kstackCompile p (loc ∘ Sum.inr) (loc (.inl ())) i

abbrev KStackCfg (K L : Type) := Turing.TM2.Cfg (fun _ : K => Bool) L (Option Bool)

def kstackCfg {K L : Type} (l : Option L) (s : KStacks K) : KStackCfg K L := ⟨l,none,s⟩

def kstackTick {K L : Type} [DecidableEq K] (M : L → KStackStmt K L) :
    Option (KStackCfg K L) → Option (KStackCfg K L) := fun x => x.bind (Turing.TM2.step M)

theorem kstackTestStep {K L : Type} [DecidableEq K] (k : K) (s : KStacks K)
    (next : Option Bool → L) : Turing.TM2.stepAux (kstackTest k next) none s =
    kstackCfg (some (next (s k).head?)) s := by
  cases h : (s k).head? with
  | none => simp [kstackTest,Turing.TM2.stepAux,kstackJump,kstackCfg,h]
  | some b => cases b <;> simp [kstackTest,Turing.TM2.stepAux,kstackJump,kstackCfg,h]

theorem kstackCompiledRun {K L : Type} [DecidableEq K] (M : L → KStackStmt K L)
    {p : KStackCode K} {s t : KStacks K} {i : ℕ} (h : KStackRun p s t i) :
    ∀ (loc : kstackPC p → L) (stop : L), (∀ j, M (loc j) = kstackCompile p loc stop j) →
    (kstackTick M)^[i] (some (kstackCfg (some (loc (kstackStart p))) s)) =
      some (kstackCfg (some stop) t) := by
  induction h with
  | nop s =>
    intro loc stop code
    simp [kstackTick,kstackCfg,kstackStart,Turing.TM2.step,code (),kstackCompile,kstackJump,Turing.TM2.stepAux]
  | push s k b =>
    intro loc stop code
    simp [kstackTick,kstackCfg,kstackStart,Turing.TM2.step,code (),kstackCompile,kstackJump,Turing.TM2.stepAux,kstackPut]
  | pop s k =>
    intro loc stop code
    simp [kstackTick,kstackCfg,kstackStart,Turing.TM2.step,code (),kstackCompile,kstackJump,Turing.TM2.stepAux,kstackPut]
  | @seq p q s t u i j _ _ P Q =>
    intro loc stop H
    rw [Function.iterate_add_apply]
    have P' := P (loc ∘ Sum.inl) (loc (.inr (kstackStart q))) (fun x => H (.inl x))
    exact (congrArg ((kstackTick M)^[j]) P').trans (Q (loc ∘ Sum.inr) stop (fun x => H (.inr x)))
  | @test k e f a s t i _ I =>
    intro loc stop H
    rw [Function.iterate_succ_apply]
    change (kstackTick M)^[i] (some (Turing.TM2.stepAux (M (loc (.inl ()))) none s)) = _
    rw [H (.inl ()),kstackCompile,kstackTestStep]
    generalize hh : (s k).head? = o at I ⊢
    cases o with
    | none =>
      dsimp only [kstackBranch] at I ⊢
      exact I _ stop (fun x => H (.inr (.inl x)))
    | some b => cases b with
      | false =>
        dsimp only [kstackBranch] at I ⊢
        exact I _ stop (fun x => H (.inr (.inr (.inl x))))
      | true =>
        dsimp only [kstackBranch] at I ⊢
        exact I _ stop (fun x => H (.inr (.inr (.inr x))))
  | @done k p s empty =>
    intro loc stop H
    change some (Turing.TM2.stepAux (M (loc (.inl ()))) none s) = _
    rw [H (.inl ()),kstackCompile,kstackTestStep,empty]
    rfl
  | @more k p s t u i j nonempty _ _ P Q =>
    intro loc stop H
    rw [Function.iterate_succ_apply]
    change (kstackTick M)^[j+i] (some (Turing.TM2.stepAux (M (loc (.inl ()))) none s)) = _
    rw [H (.inl ()),kstackCompile,kstackTestStep,Function.iterate_add_apply]
    have hs : (s k).head?.isSome = true := by cases hh : s k <;> simp_all
    simp only [hs,if_true]
    have P' := P (loc ∘ Sum.inr) (loc (.inl ())) (fun x => H (.inr x))
    exact (congrArg ((kstackTick M)^[j]) P').trans (Q loc stop H)

noncomputable def kstackMachine {K : Type} [DecidableEq K] [Fintype K] (input output : K) (p : KStackCode K) : Turing.FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ _ := Bool
  Λ := Option (kstackPC p)
  ΛFin := by letI := kstackPCFinite p; infer_instance
  main := some (kstackStart p)
  σ := Option Bool
  initialState := none
  m l := match l with
    | none => .halt
    | some i => kstackCompile p some none i

def kstackOnly {K : Type} [DecidableEq K] (k : K) (x : List Bool) : KStacks K :=
  kstackPut (fun _ => []) k x

theorem structured_stack_program_polytime {K : Type} [DecidableEq K] [Fintype K] (input output : K)
    (p : KStackCode K) (f : List Bool → List Bool) (P : Polynomial ℕ)
    (H : ∀ x, ∃ n ≤ P.eval x.length, KStackRun p (kstackOnly input x) (kstackOnly output (f x)) n) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) := by
  refine ⟨{ tm := kstackMachine input output p
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := P+1
            outputsFun := ?_ }⟩
  intro x
  let n := Classical.choose (H x)
  have hn := (Classical.choose_spec (H x)).1
  have hr := (Classical.choose_spec (H x)).2
  have h := kstackCompiledRun (fun l : Option (kstackPC p) =>
    match l with
    | none => (.halt : KStackStmt K (Option (kstackPC p)))
    | some i => kstackCompile p some none i) hr some none (fun _ => rfl)
  have ini : Turing.initList (kstackMachine input output p) x =
      kstackCfg (some (some (kstackStart p))) (kstackOnly input x) := by
    unfold Turing.initList kstackCfg
    congr 1
    funext j
    change K at j
    by_cases e : j = input
    · subst j; erw [dif_pos rfl]; exact (Function.update_self input x (fun _ => [])).symm
    · erw [dif_neg e]; exact (Function.update_of_ne e x (fun _ => [])).symm
  have fin : Turing.haltList (kstackMachine input output p) (f x) =
      kstackCfg none (kstackOnly output (f x)) := by
    unfold Turing.haltList kstackCfg
    congr 1
    funext j
    change K at j
    by_cases e : j = output
    · subst j; erw [dif_pos rfl]; exact (Function.update_self output (f x) (fun _ => [])).symm
    · erw [dif_neg e]; exact (Function.update_of_ne e (f x) (fun _ => [])).symm
  refine {steps := n+1, evals_in_steps := ?_, steps_le_m := ?_}
  · change (kstackTick (K := K) (L := Option (kstackPC p)) (fun l => match l with
        | none => (.halt : KStackStmt K (Option (kstackPC p)))
        | some i => kstackCompile p some none i))^[n+1] (some (Turing.initList (kstackMachine input output p) (x.map id))) =
        some (Turing.haltList (kstackMachine input output p) ((f x).map id))
    erw [List.map_id (l := x), List.map_id (l := f x),ini,fin,Function.iterate_succ_apply']
    rw [h]
    rfl
  · simp; omega
