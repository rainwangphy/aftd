import AFTD.Prelude
import AFTD.Kb.Tcs.Op75SubsetCompilerFunction
import AFTD.Kb.Tcs.Op75ParseNatSound
import AFTD.Kb.Tcs.Op75BlockEncodingTemplate
import AFTD.Kb.Tcs.Op75FinalEncodingTemplate
import AFTD.Kb.Tcs.Op75PositiveRatBitEncoding
import AFTD.Kb.Tcs.Op75NegativeRatBitEncoding
import AFTD.Kb.Tcs.Op75BlockTemplatePrefix
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.Op75CompactNetwork
import AFTD.Kb.Tcs.Op75FinalTemplatePrefix
import AFTD.Kb.Tcs.ReluEncodeRat
import AFTD.Kb.Tcs.Op75CompactBlock
import AFTD.Kb.Tcs.Op75ParseNat
import AFTD.Kb.Tcs.ReLUHiddenLayer
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.Op75ParseSubsetAux
import AFTD.Kb.Tcs.Op75BlockTemplateMiddle
import AFTD.Kb.Tcs.ReluEncodeVec3
import AFTD.Kb.Tcs.Op75CompactFinal
import AFTD.Kb.Tcs.Op75BlockTemplateSuffix
import AFTD.Kb.Tcs.Op75ParseSubset
import AFTD.Kb.Tcs.ReluEncodeHiddenLayer3
import AFTD.Kb.Tcs.ReluNetwork3Encode

/-!
# op75_subset_compiler_linear_time

Topic: np_completeness   Node: 4263f4c69ac2

Provenance: helper lemma. OP-75, arXiv:2610.06092, Remark 5.15. Helper for the width-three verification problem on the full unit interval.

The explicit total compiler from binary subset-sum words to width-three network encodings is computed on Boolean words with identity encodings by a finite TM2 whose running-time polynomial is aX+b for some natural numbers a and b.
-/

namespace Op75Stream
abbrev W := List Bool

inductive Action where
  | put (xs : W)
  | emit (pre mid post : W)

def run {S : Type} (step : S → Bool → S × Action) (accept : S → Bool) (bad : W) :
    S → W → W → W → W
  | s, [], _, out => if accept s then out else bad
  | s, b :: w, buf, out =>
    match step s b with
    | (t, .put xs) => run step accept bad t w (buf ++ xs) out
    | (t, .emit p m z) => run step accept bad t w [] (out ++ p ++ buf ++ m ++ buf ++ z)

structure Device (S : Type) where
  step : S → Bool → S × Action
  accept : S → Bool
  bad : W
  q : S
  hd : W

inductive K where
  | io | buf | a | b | rev
  deriving DecidableEq

instance : Fintype K := ⟨{.io, .buf, .a, .b, .rev}, by intro k; cases k <;> simp⟩

structure Tapes where
  io : W := []
  buf : W := []
  a : W := []
  b : W := []
  rev : W := []

def Tapes.get (u : Tapes) : K → W
  | .io => u.io
  | .buf => u.buf
  | .a => u.a
  | .b => u.b
  | .rev => u.rev

def Tapes.pop (u : Tapes) : K → Tapes
  | .io => {u with io := u.io.tail}
  | .buf => {u with buf := u.buf.tail}
  | .a => {u with a := u.a.tail}
  | .b => {u with b := u.b.tail}
  | .rev => {u with rev := u.rev.tail}

def Tapes.add (u v : Tapes) : Tapes :=
  ⟨u.io ++ v.io, u.buf ++ v.buf, u.a ++ v.a, u.b ++ v.b, u.rev ++ v.rev⟩

inductive L (S : Type) where
  | boot
  | scan (s : S)
  | fork (s : S) (c : Bool)
  | first (s : S) (c : Bool)
  | second (s : S) (c : Bool)
  | clear (ok : Bool)
  | finish (ok : Bool)
  deriving Fintype

variable {S : Type}
def readAt : L S → K
  | .boot => .a
  | .scan _ => .io
  | .fork _ _ => .buf
  | .first _ _ => .a
  | .second _ _ => .b
  | .clear _ => .buf
  | .finish _ => .rev

def Action.mid : Action → W
  | .emit _ m _ => m
  | .put _ => []

def Action.post : Action → W
  | .emit _ _ z => z
  | .put _ => []

def delta (d : Device S) : L S → Option Bool → Option (L S) × Tapes
  | .boot, _ => (some (.scan d.q), {rev := d.hd.reverse})
  | .scan s, none => (some (.clear (d.accept s)), {})
  | .scan s, some c =>
    match d.step s c with
    | (t, .put xs) => (some (.scan t), {buf := xs.reverse})
    | (_, .emit p _ _) => (some (.fork s c), {rev := p.reverse})
  | .fork s c, some x => (some (.fork s c), {a := [x], b := [x]})
  | .fork s c, none => (some (.first s c), {})
  | .first s c, some x => (some (.first s c), {rev := [x]})
  | .first s c, none => (some (.second s c), {rev := (d.step s c).2.mid.reverse})
  | .second s c, some x => (some (.second s c), {rev := [x]})
  | .second s c, none => (some (.scan (d.step s c).1), {rev := (d.step s c).2.post.reverse})
  | .clear ok, some _ => (some (.clear ok), {})
  | .clear ok, none => (some (.finish ok), {})
  | .finish ok, some x => (some (.finish ok), {io := if ok then [x] else []})
  | .finish ok, none => (none, {io := if ok then [] else d.bad})

open Turing Turing.TM2
abbrev Cmd (S : Type) := TM2.Stmt (fun _ : K => Bool) (L S) (Option Bool)
abbrev C (S : Type) := TM2.Cfg (fun _ : K => Bool) (L S) (Option Bool)

def cfg (l : Option (L S)) (u : Tapes) : C S := ⟨l, none, u.get⟩

def pushList (k : K) : W → Cmd S → Cmd S
  | [], p => p
  | x :: xs, p => pushList k xs (.push k (fun _ => x) p)

theorem pushList_aux (k : K) (w : W) (p : Cmd S) (v : Option Bool) (u : K → W) :
    stepAux (pushList k w p) v u = stepAux p v (Function.update u k (w ++ u k)) := by
  induction w generalizing p with
  | nil =>
    simp only [pushList, List.nil_append, Function.update_eq_self]
  | cons x xs ih =>
    rw [pushList, ih, stepAux, Function.update_self, Function.update_idem]
    rfl

def writeGo (r : Option (L S) × Tapes) : Cmd S :=
  pushList .io r.2.io <| pushList .buf r.2.buf <| pushList .a r.2.a <|
  pushList .b r.2.b <| pushList .rev r.2.rev <|
  .load (fun _ => none) (match r.1 with | none => .halt | some l => .goto (fun _ => l))

theorem writeGo_aux (r : Option (L S) × Tapes) (v : Option Bool) (u : Tapes) :
    stepAux (writeGo r) v u.get = cfg r.1 (r.2.add u) := by
  rcases r with ⟨_ | l, t⟩ <;>
    simp only [writeGo, pushList_aux, stepAux, cfg] <;>
    congr 1 <;> funext k <;> cases k <;> rfl

def program (d : Device S) (l : L S) : Cmd S :=
  .pop (readAt l) (fun _ x => x) <|
  .branch Option.isSome
    (.branch (fun x => x.getD false) (writeGo (delta d l (some true)))
      (writeGo (delta d l (some false))))
    (writeGo (delta d l none))

theorem tick (d : Device S) (l : L S) (u : Tapes) :
    TM2.step (program d) (cfg (some l) u) =
      some (cfg (delta d l (u.get (readAt l)).head?).1
        ((delta d l (u.get (readAt l)).head?).2.add (u.pop (readAt l)))) := by
  have hu : Function.update u.get (readAt l) (u.get (readAt l)).tail = (u.pop (readAt l)).get := by
    generalize readAt l = j
    funext k
    cases j <;> cases k <;> rfl
  change some (stepAux (program d l) none u.get) = _
  rw [program, stepAux, hu]
  cases h : (u.get (readAt l)).head? with
  | none => exact congrArg some (writeGo_aux _ none _)
  | some x => cases x <;> exact congrArg some (writeGo_aux _ _ _)

def R (d : Device S) (l : L S) (u : Tapes) (r : Option (L S)) (v : Tapes) (n : ℕ) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (TM2.step (program d)) (cfg (some l) u) (some (cfg r v)) n)

variable {d : Device S} {l l' : L S} {u u' v : Tapes} {r : Option (L S)} {n m : ℕ}

theorem R.mono (h : R d l u r v n) (hn : n ≤ m) : R d l u r v m := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, le_trans e.steps_le_m hn⟩⟩

theorem R.thenRun (h : R d l u (some l') u' n) (g : R d l' u' r v m) :
    R d l u r v (n + m) := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := g
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ a b⟩

theorem one (h : delta d l (u.get (readAt l)).head? = (r, u')) :
    R d l u r (u'.add (u.pop (readAt l))) 1 := by
  refine ⟨{ steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }⟩
  have he := tick d l u
  rw [h] at he
  exact he

end Op75Stream

namespace Op75Stream
variable {S : Type} (d : Device S)

theorem single (l : L S) (u : Tapes) :
    R d l u (delta d l (u.get (readAt l)).head?).1
      ((delta d l (u.get (readAt l)).head?).2.add (u.pop (readAt l))) 1 :=
  one rfl

theorem forkRun (s : S) (c : Bool) (w xs a b out : W) :
    R d (.fork s c) ⟨w, xs, a, b, out⟩ (some (.first s c))
      ⟨w, [], xs.reverse ++ a, xs.reverse ++ b, out⟩ (xs.length + 1) := by
  induction xs generalizing a b with
  | nil => exact single d (.fork s c) ⟨w, [], a, b, out⟩
  | cons x xs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((single d (.fork s c) ⟨w, x :: xs, a, b, out⟩).thenRun
      (ih (x :: a) (x :: b))).mono (by omega)

theorem firstRun (s : S) (c : Bool) (w a b out : W) :
    R d (.first s c) ⟨w, [], a, b, out⟩ (some (.second s c))
      ⟨w, [], [], b, (d.step s c).2.mid.reverse ++ (a.reverse ++ out)⟩ (a.length + 1) := by
  induction a generalizing out with
  | nil => exact single d (.first s c) ⟨w, [], [], b, out⟩
  | cons x a ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((single d (.first s c) ⟨w, [], x :: a, b, out⟩).thenRun
      (ih (x :: out))).mono (by omega)

theorem secondRun (s : S) (c : Bool) (w b out : W) :
    R d (.second s c) ⟨w, [], [], b, out⟩ (some (.scan (d.step s c).1))
      ⟨w, [], [], [], (d.step s c).2.post.reverse ++ (b.reverse ++ out)⟩ (b.length + 1) := by
  induction b generalizing out with
  | nil => exact single d (.second s c) ⟨w, [], [], [], out⟩
  | cons x b ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((single d (.second s c) ⟨w, [], [], x :: b, out⟩).thenRun
      (ih (x :: out))).mono (by omega)

theorem emitRun (s t : S) (c : Bool) (w buf out p m z : W)
    (h : d.step s c = (t, .emit p m z)) :
    R d (.scan s) ⟨c :: w, buf.reverse, [], [], out.reverse⟩ (some (.scan t))
      ⟨w, [], [], [], (out ++ p ++ buf ++ m ++ buf ++ z).reverse⟩ (4 + 3 * buf.length) := by
  have e := single d (.scan s) ⟨c :: w, buf.reverse, [], [], out.reverse⟩
  simp only [readAt, Tapes.get, List.head?_cons, delta, h, Tapes.add, Tapes.pop,
    List.tail_cons, List.nil_append] at e
  have f := forkRun d s c w buf.reverse [] [] (p.reverse ++ out.reverse)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at f
  have g := firstRun d s c w buf buf (p.reverse ++ out.reverse)
  have k := secondRun d s c w buf
    (m.reverse ++ (buf.reverse ++ (p.reverse ++ out.reverse)))
  simp only [h, Action.mid, Action.post] at g k
  simp only [List.reverse_append]
  exact (((e.thenRun f).thenRun g).thenRun k).mono (by omega)

theorem clearRun (ok : Bool) (buf out : W) :
    R d (.clear ok) ⟨[], buf, [], [], out⟩ (some (.finish ok))
      ⟨[], [], [], [], out⟩ (buf.length + 1) := by
  induction buf with
  | nil => exact single d (.clear ok) ⟨[], [], [], [], out⟩
  | cons x xs ih =>
    exact ((single d (.clear ok) ⟨[], x :: xs, [], [], out⟩).thenRun ih).mono
      (by simp only [List.length_cons]; omega)

theorem finishRun (ok : Bool) (out acc : W) :
    R d (.finish ok) ⟨acc, [], [], [], out⟩ none
      ⟨(if ok then out.reverse else d.bad) ++ acc, [], [], [], []⟩ (out.length + 1) := by
  induction out generalizing acc with
  | nil => cases ok <;> exact single d (.finish _) ⟨acc, [], [], [], []⟩
  | cons x xs ih =>
    cases ok
    · exact ((single d (.finish false) ⟨acc, [], [], [], x :: xs⟩).thenRun (ih acc)).mono
        (by simp only [List.length_cons]; omega)
    · simp only [if_true, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((single d (.finish true) ⟨acc, [], [], [], x :: xs⟩).thenRun (ih (x :: acc))).mono
        (by simp only [List.length_cons]; omega)

def Action.cost : Action → ℕ
  | .put xs => 1 + 5 * xs.length
  | .emit p m z => 4 + p.length + m.length + z.length

theorem scanRun (k : ℕ) (hk : ∀ s c, (d.step s c).2.cost ≤ k) (s : S) (w buf out : W) :
    R d (.scan s) ⟨w, buf.reverse, [], [], out.reverse⟩ none
      ⟨run d.step d.accept d.bad s w buf out, [], [], [], []⟩
      (k * w.length + 5 * buf.length + out.length + 3) := by
  induction w generalizing s buf out with
  | nil =>
    have e := single d (.scan s) ⟨[], buf.reverse, [], [], out.reverse⟩
    have f := clearRun d (d.accept s) buf.reverse out.reverse
    have g := finishRun d (d.accept s) out.reverse []
    simp only [List.reverse_reverse, List.append_nil] at g
    exact ((e.thenRun f).thenRun g).mono (by simp only [List.length_reverse]; omega)
  | cons c w ih =>
    have hb := hk s c
    rw [run]
    obtain ⟨t, a, ha⟩ : ∃ t a, d.step s c = (t, a) := ⟨_, _, rfl⟩
    cases a
    case put xs =>
      rw [ha]
      have h := ha
      have e := single d (.scan s) ⟨c :: w, buf.reverse, [], [], out.reverse⟩
      simp only [readAt, Tapes.get, List.head?_cons, delta, h, Tapes.add, Tapes.pop,
        List.tail_cons, List.nil_append] at e
      have g := ih t (buf ++ xs) out
      simp only [List.reverse_append] at g
      refine (e.thenRun g).mono ?_
      simp only [h, Action.cost] at hb
      simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    case emit p m z =>
      rw [ha]
      have h := ha
      refine ((emitRun d s t c w buf out p m z h).thenRun
        (ih t [] (out ++ p ++ buf ++ m ++ buf ++ z))).mono ?_
      simp only [h, Action.cost] at hb
      simp only [List.length_append, List.length_nil, List.length_cons, Nat.mul_succ]
      omega

end Op75Stream

namespace Op75Stream
open Turing
variable {S : Type} [Fintype S] (d : Device S)

abbrev machine : FinTM2 where
  K := K
  k₀ := K.io
  k₁ := K.io
  Γ _ := Bool
  Λ := L S
  main := L.boot
  σ := Option Bool
  initialState := none
  m := program d

theorem start_eq (w : W) :
    initList (machine d) w = cfg (some (L.boot (S := S))) ⟨w, [], [], [], []⟩ := by
  unfold initList cfg
  congr 1
  funext k
  change K at k
  cases k <;> rfl

theorem end_eq (w : W) :
    haltList (machine d) w = cfg (S := S) none ⟨w, [], [], [], []⟩ := by
  unfold haltList cfg
  congr 1
  funext k
  change K at k
  cases k <;> rfl

theorem realizes (f : W → W) (hf : ∀ w, run d.step d.accept d.bad d.q w [] d.hd = f w) :
    ∃ a b : ℕ, ∃ M : TM2ComputableInPolyTime (id : W → W) (id : W → W) f,
      M.time = Polynomial.C a * Polynomial.X + Polynomial.C b := by
  let k := ∑ s : S, ∑ c : Bool, (d.step s c).2.cost
  have hk : ∀ s c, (d.step s c).2.cost ≤ k := by
    intro s c
    apply le_trans (Finset.single_le_sum (f := fun c => (d.step s c).2.cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
    exact Finset.single_le_sum (f := fun s => ∑ c : Bool, (d.step s c).2.cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  let p : Polynomial ℕ := Polynomial.C k * Polynomial.X + Polynomial.C (d.hd.length + 4)
  let outputs : ∀ w : W, TM2OutputsInTime (machine d) w (some (f w)) (p.eval w.length) := by
    intro w
    have e := single d .boot ⟨w, [], [], [], []⟩
    simp only [readAt, delta, Tapes.add, Tapes.pop,
      List.tail_nil, List.nil_append, List.append_nil] at e
    have h := e.thenRun (scanRun d k hk d.q w [] d.hd)
    rw [hf] at h
    have hn : 1 + (k * w.length + 5 * ([] : W).length + d.hd.length + 3) ≤ p.eval w.length := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_nil]
      omega
    unfold TM2OutputsInTime
    rw [start_eq, Option.map_some, end_eq]
    exact Classical.choice (h.mono hn)
  refine ⟨k, d.hd.length + 4,
    { tm := machine d
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := p
      outputsFun := ?_ }, rfl⟩
  intro w
  change TM2OutputsInTime (machine d) (w.map (@id Bool)) (some ((f w).map (@id Bool))) (p.eval w.length)
  rw [List.map_id, List.map_id]
  exact outputs w

end Op75Stream

namespace Op75Stream.Subset

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

inductive S where
  | mark
  | read (weight seen ok : Bool)
  | digit (weight : Bool)
  | done
  | dead
  deriving Fintype

def q : S := .mark

def hd : W := relu_encode_vec3 ![1,0,0] ++ relu_encode_vec3 ![0,0,0]

def bad : W := relu_network3_encode (op75_compact_network [] 1)

def front : Bool → Bool → W
  | true, _ => op75_block_template_prefix ++ [false]
  | false, nz => op75_final_template_prefix ++ [nz]

def between : Bool → Bool → W
  | true, nz => relu_encode_nat 1 ++ op75_block_template_middle ++ [nz]
  | false, _ => relu_encode_nat 1 ++ [false]

def back : Bool → W
  | true => relu_encode_nat 1 ++ op75_block_template_suffix
  | false => relu_encode_nat 1 ++ [false] ++ relu_encode_vec3 ![1,1,1] ++ relu_encode_rat 0

def nextS : Bool → S
  | true => .mark
  | false => .done

def accept : S → Bool
  | .done => true
  | _ => false

-- The buffer contains digit pairs without the terminating false.
-- The first digit makes the magnitude nonzero on any canonical word.
-- The latest digit must be true when a nonempty field terminates.
def step : S → Bool → S × Action
  | .mark, b => (.read b false true, .put [])
  | .read h _ _, true => (.digit h, .put [])
  | .digit h, b => (.read h true b, .put [true, b])
  | .read h nz true, false =>
      (nextS h, .emit (front h nz) (false :: between h nz) (false :: back h))
  | .read _ _ false, false => (.dead, .put [])
  | .done, _ => (.dead, .put [])
  | .dead, _ => (.dead, .put [])

def render (h nz : Bool) (f : W) : W :=
  front h nz ++ f ++ between h nz ++ f ++ back h

def block (a : ℕ) : W :=
  (op75_compact_block a).flatMap (fun l => true :: relu_encode_hidden_layer3 l)

def target (t : ℕ) : W :=
  (true :: relu_encode_hidden_layer3 (op75_compact_final t)) ++
    [false] ++ relu_encode_vec3 ![1,1,1] ++ relu_encode_rat 0

def body (as : List ℕ) (t : ℕ) : W :=
  (as.flatMap op75_compact_block).flatMap (fun l => true :: relu_encode_hidden_layer3 l) ++
    target t

theorem render_block (a : ℕ) :
    render true (decide (0 < a)) (relu_encode_nat a) = block a := by
  unfold block
  rw [op75_block_encoding_template, op75_positive_rat_bit_encoding, op75_negative_rat_bit_encoding]
  simp only [render, front, between, back, List.append_assoc, List.cons_append, List.nil_append]

theorem render_target (a : ℕ) :
    render false (decide (0 < a)) (relu_encode_nat a) = target a := by
  unfold target
  rw [op75_final_encoding_template, op75_negative_rat_bit_encoding, op75_positive_rat_bit_encoding]
  simp only [render, front, between, back, List.append_assoc, List.cons_append, List.nil_append]

theorem run_dead (w buf out : W) : run step accept bad .dead w buf out = bad := by
  induction w generalizing buf with
  | nil => rfl
  | cons b tail ih =>
      change run step accept bad .dead tail (buf ++ []) out = bad
      exact ih _

theorem run_done_cons (b : Bool) (w out : W) :
    run step accept bad .done (b :: w) [] out = bad := by
  exact run_dead w [] out

theorem read_stop (h seen ok : Bool) (w buf out : W) :
    run step accept bad (.read h seen ok) (false :: w) buf out =
      if ok then run step accept bad (nextS h) w [] (out ++ render h seen (buf ++ [false]))
      else bad := by
  cases ok with
  | false => exact run_dead w (buf ++ []) out
  | true =>
      simp only [run, step, render, List.append_assoc, List.cons_append, List.nil_append,
        ↓reduceIte]

theorem read_more (h seen ok b : Bool) (w buf out : W) :
    run step accept bad (.read h seen ok) (true :: b :: w) buf out =
      run step accept bad (.read h true b) w (buf ++ [true,b]) out := by
  simp only [run, step, List.append_nil]

theorem read_number (h seen ok : Bool) (w buf out : W) :
    run step accept bad (.read h seen ok) w buf out =
      match op75_parse_nat w with
      | none => bad
      | some (a, rest, nz) =>
          if nz || ok then
            run step accept bad (nextS h) rest []
              (out ++ render h (seen || nz) (buf ++ relu_encode_nat a))
          else bad := by
  have hz : relu_encode_nat 0 = [false] := by simp [relu_encode_nat]
  induction w using List.twoStepInduction generalizing seen ok buf with
  | nil => rfl
  | singleton head =>
      cases head with
      | false => simp only [read_stop, op75_parse_nat, hz, Bool.false_or, Bool.or_false]
      | true => rfl
  | cons_cons head bit tail ih _ =>
      cases head with
      | false => simp only [read_stop, op75_parse_nat, hz, Bool.false_or, Bool.or_false]
      | true =>
          rw [read_more, ih]
          simp only [op75_parse_nat]
          cases hp : op75_parse_nat tail with
          | none => rfl
          | some value =>
              obtain ⟨n, rest, nz⟩ := value
              cases hc : nz || bit with
              | false => simp only [hc, Bool.false_eq_true, ↓reduceIte]
              | true =>
                  have hh : op75_parse_nat (true :: bit :: tail) =
                      some (bit.toNat + 2*n, rest, true) := by
                    simp only [op75_parse_nat, hp, hc, ↓reduceIte]
                  have he : relu_encode_nat (bit.toNat + 2*n) =
                      true :: bit :: relu_encode_nat n := by
                    apply List.append_cancel_right (bs := rest)
                    rw [← (op75_parse_nat_sound _ _ _ _ hh).1]
                    change true :: bit :: tail = true :: bit :: (relu_encode_nat n ++ rest)
                    rw [(op75_parse_nat_sound _ _ _ _ hp).1]
                  simp only [hc, Bool.or_true, Bool.true_or, ↓reduceIte, he,
                    List.append_assoc, List.cons_append, List.nil_append]

theorem read_start (b : Bool) (w out : W) :
    run step accept bad .mark (b :: w) [] out =
      match op75_parse_nat w with
      | none => bad
      | some (a, rest, nz) =>
          run step accept bad (nextS b) rest [] (out ++ render b nz (relu_encode_nat a)) := by
  change run step accept bad (.read b false true) w [] out = _
  rw [read_number]
  cases hp : op75_parse_nat w with
  | none => rfl
  | some value =>
      obtain ⟨a, rest, nz⟩ := value
      simp only [Bool.or_true, Bool.false_or, List.nil_append, ↓reduceIte]

theorem run_mark (fuel : ℕ) (w out : W) (hf : w.length < fuel) :
    run step accept bad .mark w [] out =
      match op75_parse_subset_aux fuel w with
      | none => bad
      | some (as,t) => out ++ body as t := by
  induction fuel generalizing w out with
  | zero => omega
  | succ fuel ih =>
      cases w with
      | nil => rfl
      | cons b tail =>
          rw [read_start]
          cases b with
          | false =>
              simp only [op75_parse_subset_aux]
              cases hp : op75_parse_nat tail with
              | none => rfl
              | some value =>
                  obtain ⟨a, rest, nz⟩ := value
                  have hpos : nz = decide (0 < a) := by
                    simpa only [Nat.pos_iff_ne_zero] using (op75_parse_nat_sound _ _ _ _ hp).2
                  cases rest with
                  | nil =>
                      simp only [hpos, nextS, render_target, body, List.flatMap_nil,
                        List.nil_append, run, accept, ↓reduceIte]
                  | cons b rest => simp only [nextS, run_done_cons]
          | true =>
              simp only [op75_parse_subset_aux]
              cases hp : op75_parse_nat tail with
              | none => rfl
              | some value =>
                  obtain ⟨a, rest, nz⟩ := value
                  obtain ⟨htail, hnz⟩ := op75_parse_nat_sound _ _ _ _ hp
                  have hpos : nz = decide (0 < a) := by
                    simpa only [Nat.pos_iff_ne_zero] using hnz
                  have hs : rest.length < fuel := by
                    rw [List.length_cons, htail, List.length_append] at hf
                    omega
                  simp only [hpos, nextS, render_block]
                  rw [ih rest _ hs]
                  cases hq : op75_parse_subset_aux fuel rest with
                  | none => rfl
                  | some value =>
                      obtain ⟨as,t⟩ := value
                      simp only [body, block, List.flatMap_cons, List.flatMap_append,
                        List.append_assoc]

theorem correct (w : W) :
    run step accept bad q w [] hd = op75_subset_compiler_function w := by
  unfold q op75_subset_compiler_function op75_parse_subset
  rw [run_mark (w.length + 1) w hd (Nat.lt_succ_self _)]
  cases hp : op75_parse_subset_aux (w.length + 1) w with
  | none => rfl
  | some value =>
      obtain ⟨as,t⟩ := value
      simp only [hd, body, target, relu_network3_encode, op75_compact_network,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
        List.cons_append, List.nil_append]

end Op75Stream.Subset

theorem op75_subset_compiler_linear_time :
    ∃ a b : ℕ, ∃ M : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) op75_subset_compiler_function,
      M.time = Polynomial.C a * Polynomial.X + Polynomial.C b := by
  let d : Op75Stream.Device Op75Stream.Subset.S :=
    ⟨Op75Stream.Subset.step, Op75Stream.Subset.accept, Op75Stream.Subset.bad,
      Op75Stream.Subset.q, Op75Stream.Subset.hd⟩
  exact Op75Stream.realizes d _ Op75Stream.Subset.correct
