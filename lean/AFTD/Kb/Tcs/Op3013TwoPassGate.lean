import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_two_pass_gate

Topic: automata   Node: 0141b138bb2f

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Two-pass gate for the long-suffix part of the linear bound. See the campaign note two_pass.md. Experiment 83063 checks the application.

The two-pass rule holds for every advancing counter and letter labelling. Under the state budget of the rule, a single admissible language excludes each word prepared by the base cover that misses the first scan, releases at p, hits the second scan shifted by P and has the prescribed tail alignment.
-/

namespace GateWidth.Cycle
variable {α : Type}

def Prepared (f : ℕ → α → ℕ) (n : ℕ) (w : List α) : Prop :=
  ∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
    p+n ≤ w.length+i → f i w[p] = i+1

def Rule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (h b y : ℕ) (scan : ℕ → α → Prop) (fire : α → Prop),
    d < h → h+(h-d)+1 ≤ n → b+n ≤ d+h → y+n ≤ d+h →
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D p P : ℕ),
      Ready f t w n d e r D → Prepared f n w → r ≤ y →
      h ≤ p → p+1 = b+P → P ≤ e+1 → h+P+1+d = w.length+y →
      (∀ i, ∀ hi : i < w.length, d ≤ i → i < h → ¬ scan i w[i]) →
      (∀ i, ∀ hi : i < w.length, h ≤ i → i < p → ¬ fire w[i]) →
      (∀ hp : p < w.length, fire w[p]) →
      (∃ i, ∃ hi : i < w.length, d+P ≤ i ∧ i < h+P ∧ scan (i-P) w[i]) → w ∉ K

end GateWidth.Cycle

namespace GateWidth.Cycle

set_option maxHeartbeats 1200000

structure Counter (α : Type) where
  f : ℕ → α → ℕ
  n : ℕ
  d : ℕ
  h : ℕ
  b : ℕ
  y : ℕ
  scan : ℕ → α → Prop
  fire : α → Prop
  hf : ∀ i x, i+1 ≤ f i x
  dh : d < h
  room : h+(h-d)+1 ≤ n
  rb : b+n ≤ d+h
  ry : y+n ≤ d+h

namespace Counter
variable {α : Type} (C : Counter α)

lemma bounds : C.d < C.h ∧ C.h < C.n ∧ C.b ≤ C.d ∧ C.y ≤ C.d ∧
    C.b+C.n ≤ C.d+C.h ∧ C.y+C.n ≤ C.d+C.h := by
  have := C.room
  have := C.dh
  have := C.rb
  have := C.ry
  omega

/-- At h the first pass may wait. A hit on the scan overrides the wait
and uses the second return instead. -/
noncomputable def step (q : ℕ × ℕ) (x : α) : ℕ × ℕ := by
  classical
  exact if C.n < q.1 then (C.n+1,0)
    else if q.1 < C.d then
      if C.f q.1 x = q.1+1 then (q.1+1,0) else (C.n+1,0)
    else if q.1 < C.h then (q.1+1,Span.bit (q.2 ≠ 0 ∨ C.scan q.1 x))
    else if q.2 ≠ 0 then (C.y,0)
    else if C.fire x then (C.b,0) else (q.1,0)

def lang : Language α := {w : List α | (w.foldl C.step (0,0)).1 ≠ C.d}

lemma step_shape (q : ℕ × ℕ) (x : α) (hq : Span.shape C.n 1 C.d C.h C.h q) :
    Span.shape C.n 1 C.d C.h C.h (C.step q x) := by
  rcases q with ⟨i,v⟩
  have dims := C.bounds
  have sink : Span.shape C.n 1 C.d C.h C.h (C.n+1,0) := Or.inl ⟨rfl,rfl⟩
  have base (j : ℕ) (hj : j ≤ C.h) : Span.shape C.n 1 C.d C.h C.h (j,0) :=
    Or.inr ⟨hj,Or.inl rfl⟩
  dsimp only [Span.shape] at hq
  dsimp only [step]
  split
  · exact sink
  split
  · split
    · exact base _ (by omega)
    · exact sink
  split
  · unfold Span.bit
    split
    · exact Or.inr ⟨by omega,Or.inr ⟨by omega,by omega,rfl⟩⟩
    · exact base _ (by omega)
  split
  · exact base _ (by omega)
  split
  · exact base _ (by omega)
  · exact base _ (by omega)

lemma step_tracks (q : ℕ × ℕ) (r : ℕ) (x : α) (hq : Span.tracks C.n C.d q.1 r) :
    Span.tracks C.n C.d (C.step q x).1 (C.f r x) := by
  rcases q with ⟨i,v⟩
  have dims := C.bounds
  have grow := C.hf r x
  dsimp only [Span.tracks] at hq
  dsimp only [step]
  split
  · exact Or.inl (Nat.lt_succ_self _)
  split
  · split
    · change Span.tracks C.n C.d (i+1) (C.f r x)
      unfold Span.tracks
      by_cases eq : i = r
      · subst r
        omega
      · omega
    · exact Or.inl (Nat.lt_succ_self _)
  have ir : i ≤ r := by omega
  split
  · change Span.tracks C.n C.d (i+1) (C.f r x)
    unfold Span.tracks
    omega
  split
  · change Span.tracks C.n C.d C.y (C.f r x)
    unfold Span.tracks
    omega
  split
  · change Span.tracks C.n C.d C.b (C.f r x)
    unfold Span.tracks
    omega
  · change Span.tracks C.n C.d i (C.f r x)
    unfold Span.tracks
    omega

lemma safe : admissible C.f C.n C.d C.lang := by
  have dims := C.bounds
  have size := C.room
  have run (w : List α) : Span.shape C.n 1 C.d C.h C.h (w.foldl C.step (0,0)) ∧
      Span.tracks C.n C.d (w.foldl C.step (0,0)).1 (w.foldl C.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨C.step_shape _ x ih.1,C.step_tracks _ _ x ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := Span.envelope C.n 1 C.d C.h C.h (by omega) (by omega) (by omega)
  let T : ℕ × ℕ → Language α := fun q => {w : List α | (w.foldl C.step q).1 ≠ C.d}
  have sub : Set.range C.lang.leftQuotient ⊆ T '' (Q : Set (ℕ × ℕ)) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v.foldl C.step (0,0), hQ _ (run v).1, Language.ext fun w => ?_⟩
    change (w.foldl C.step (v.foldl C.step (0,0))).1 ≠ C.d ↔
      ((v++w).foldl C.step (0,0)).1 ≠ C.d
    rw [List.foldl_append]
  have fin := Q.finite_toSet.image T
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub), ?_, ?_⟩
  · unfold myhill_nerode_index
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := T) Q.finite_toSet).trans ?_)
    rw [Set.ncard_coe_finset]
    exact hcard
  · intro w hw hw'
    change (w.foldl C.step (0,0)).1 ≠ C.d
    have h := (run w).2
    unfold Span.tracks at h
    omega

def seen (w : List α) (P j : ℕ) : Prop :=
  ∃ i, ∃ hi : i < w.length, C.d+P ≤ i ∧ i < j ∧ C.scan (i-P) w[i]

lemma seen_succ (w : List α) (P j : ℕ) (hj : j < w.length) (low : C.d+P ≤ j) :
    (Span.bit (C.seen w P j) ≠ 0 ∨ C.scan (j-P) w[j]) = C.seen w P (j+1) := by
  rw [Span.bit_ne_iff]
  apply propext
  constructor
  · rintro (⟨i,hi,h₁,h₂,h₃⟩ | h)
    · exact ⟨i,hi,h₁,by omega,h₃⟩
    · exact ⟨j,hj,low,by omega,h⟩
  · rintro ⟨i,hi,h₁,h₂,h₃⟩
    by_cases eq : i = j
    · subst i
      exact Or.inr h₃
    exact Or.inl ⟨i,hi,h₁,by omega,h₃⟩

lemma pass (w : List α) (P : ℕ) (hw : C.h+P < w.length)
    (start : (w.take (C.d+P)).foldl C.step (0,0) = (C.d,0)) :
    (w.take (C.h+P)).foldl C.step (0,0) = (C.h,Span.bit (C.seen w P (C.h+P))) := by
  have dims := C.bounds
  have zero : Span.bit (C.seen w P (C.d+P)) = 0 := Span.bit_zero (by
    rintro ⟨_,_,lo,hi,_⟩
    omega)
  have run := wsegment w C.step (fun i => (i-P,Span.bit (C.seen w P i))) (C.d+P) (C.h+P)
    (by rw [zero,Nat.add_sub_cancel]; exact start) (by omega) hw.le
  rw [Nat.add_sub_cancel] at run
  apply run
  intro i lo hi hi'
  change C.step (i-P,Span.bit (C.seen w P i)) w[i] =
    (i+1-P,Span.bit (C.seen w P (i+1)))
  simp only [step,if_neg (show ¬ C.n < i-P by omega), if_neg (show ¬ i-P < C.d by omega),
    if_pos (show i-P < C.h by omega), C.seen_succ w P i hi' lo, show i+1-P=i-P+1 by omega]

lemma climb (w : List α) (u P : ℕ) (hu : P ≤ u) (hud : u ≤ C.d+P)
    (hw : C.d+P ≤ w.length) (start : (w.take u).foldl C.step (0,0) = (u-P,0))
    (unit : ∀ i, ∀ hi : i < w.length, u ≤ i → i < C.d+P → C.f (i-P) w[i] = i-P+1) :
    (w.take (C.d+P)).foldl C.step (0,0) = (C.d,0) := by
  have dims := C.bounds
  have run := wsegment w C.step (fun i => (i-P,0)) u (C.d+P) start hud hw
  rw [Nat.add_sub_cancel] at run
  apply run
  intro i lo hi hi'
  simp only [step,if_neg (show ¬ C.n < i-P by omega),if_pos (show i-P < C.d by omega),
    if_pos (unit i hi' lo hi),show i+1-P=i-P+1 by omega]

lemma release (w : List α) (p : ℕ) (hp : p < w.length) (late : C.h ≤ p)
    (pre : ∀ i, ∀ hi : i < w.length, i < C.d → C.f i w[i] = i+1)
    (no : ∀ i, ∀ hi : i < w.length, C.d ≤ i → i < C.h → ¬ C.scan i w[i])
    (wait : ∀ i, ∀ hi : i < w.length, C.h ≤ i → i < p → ¬ C.fire w[i])
    (hit : ∀ hp : p < w.length, C.fire w[p]) :
    (w.take (p+1)).foldl C.step (0,0) = (C.b,0) := by
  have dims := C.bounds
  have first := C.climb w 0 0 le_rfl (by omega) (by omega) (by simp)
    (fun i hi _ hi' => by simpa using pre i hi (by omega))
  have scan := C.pass w 0 (by omega) first
  have miss : Span.bit (C.seen w 0 (C.h+0)) = 0 := by
    apply Span.bit_zero
    rintro ⟨i,hi,di,ih,hs⟩
    exact no i hi (by omega) (by omega) (by simpa using hs)
  rw [miss,Nat.add_zero] at scan
  have gate : (w.take p).foldl C.step (0,0) = (C.h,0) := by
    apply wsegment w C.step (fun _ => (C.h,0)) C.h p scan late hp.le
    intro i lo hi hi'
    simp only [step,if_neg (show ¬ C.n < C.h by omega),if_neg (show ¬ C.h < C.d by omega),
      if_neg (lt_irrefl _),if_neg (show ¬ (0:ℕ) ≠ 0 by simp),if_neg (wait i hi' lo hi)]
  rw [List.take_succ_eq_append_getElem hp,List.foldl_append,gate,List.foldl_cons,List.foldl_nil]
  simp only [step,if_neg (show ¬ C.n < C.h by omega),if_neg (show ¬ C.h < C.d by omega),
    if_neg (lt_irrefl _),if_neg (show ¬ (0:ℕ) ≠ 0 by simp),if_pos (hit hp)]

lemma reject (t : α → ℕ) (w : List α) (e r D p P : ℕ)
    (ready : Ready C.f t w C.n C.d e r D) (prep : Prepared C.f C.n w) (ry : r ≤ C.y)
    (late : C.h ≤ p) (shift : p+1 = C.b+P) (small : P ≤ e+1)
    (total : C.h+P+1+C.d = w.length+C.y)
    (no : ∀ i, ∀ hi : i < w.length, C.d ≤ i → i < C.h → ¬ C.scan i w[i])
    (wait : ∀ i, ∀ hi : i < w.length, C.h ≤ i → i < p → ¬ C.fire w[i])
    (hit : ∀ hp : p < w.length, C.fire w[p])
    (signal : C.seen w P (C.h+P)) : w ∉ C.lang := by
  have dims := C.bounds
  have len := ready.len
  have eqn := ready.eqn
  have first := C.release w p (by omega) late ready.pre no wait hit
  have reach := C.climb w (p+1) P (by omega) (by omega) (by omega)
    (by rw [show p+1-P=C.b by omega]; exact first) (by
      intro i hi lo hi'
      exact prep (i-P) i hi (by omega) (by omega) (by omega))
  have scan := C.pass w P (by omega) reach
  have hp : C.h+P < w.length := by omega
  have second : (w.take (C.h+P+1)).foldl C.step (0,0) = (C.y,0) := by
    rw [List.take_succ_eq_append_getElem hp,List.foldl_append,scan,List.foldl_cons,List.foldl_nil]
    simp only [step,if_neg (show ¬ C.n < C.h by omega),if_neg (show ¬ C.h < C.d by omega),
      if_neg (lt_irrefl _),if_pos (Span.bit_nonzero signal)]
  let A := w.length-C.d
  have finish := C.climb w (C.h+P+1) A (by unfold A; omega) (by unfold A; omega)
    (by unfold A; omega) (by rw [show C.h+P+1-A=C.y by unfold A; omega]; exact second) (by
      intro i hi lo hi'
      have tail := ready.tail i hi (by omega)
      apply ready.ht
      · unfold A
        omega
      · unfold A at *
        omega)
  rw [show C.d+A=w.length by unfold A; omega,List.take_length] at finish
  change ¬ (w.foldl C.step (0,0)).1 ≠ C.d
  rw [finish]
  simp

end Counter
end GateWidth.Cycle

theorem op_3013_two_pass_gate {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) : GateWidth.Cycle.Rule f t n d := by
  intro h b y scan fire dh room rb ry
  let C : GateWidth.Cycle.Counter α := ⟨f,n,d,h,b,y,scan,fire,hf,dh,room,rb,ry⟩
  exact ⟨C.lang,C.safe,C.reject t⟩
