import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ShiftedMasks
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_preterminal_masks

Topic: automata   Node: a73b6f5a91d9

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. The mask construction of op_3013_shifted_masks with a separate later wait. See backward.md and experiment 86412.

For the upper segment of a Ready word, fix an initial wait C at A and prescribe a mask and a final site W per displacement δ. At cost E+1 force the following simultaneously. If the initial wait delays by s, 1≤δ≤E and the first F from W+s+δ is at W+e, any masked match at lag s in the nominal interval [A+δ,W) forces a match there at lag s+δ, strictly later in physical time than some first match. In particular δ need not use up the excess or be within the certified lower suffix length of it.
-/

namespace GateWidth.Pretrace
open GateWidth.Anchor
open scoped Classical
variable {α : Type}
set_option maxHeartbeats 1400000

structure Sweep (α : Type) where
  f : ℕ → α → ℕ
  C : α → Prop
  mask : ℕ → α → Prop
  n : ℕ
  d : ℕ
  A : ℕ
  δ : ℕ
  W : ℕ
  F : α → Prop

namespace Sweep
variable (g : Sweep α)

noncomputable def step (q : ℕ) (a : α) :=
  if q < g.d then min (g.d+1) (g.f q a)
  else if q=g.A ∧ ¬g.C a then q
  else if g.A+g.δ ≤ q ∧ q < g.W ∧ g.mask q a then q+1-g.δ
  else if q=g.W ∧ ¬g.F a then q
  else if q < g.n then q+1 else g.d

def lang : Language α := {w | w.foldl g.step 0 ≠ g.d}

structure Ok : Prop where
  up : ∀ q a, q+1 ≤ g.f q a
  start : g.d < g.A
  order : g.A < g.W
  room : g.W ≤ g.n
  pos : 0 < g.δ

lemma safe (ok : g.Ok) : admissible g.f g.n g.d g.lang := by
  have := ok.start
  have := ok.room
  have := ok.order
  have := ok.pos
  have sm := small g.step {q | q ≠ g.d} g.n (by intro q a h; unfold step; split_ifs <;> omega)
  refine ⟨sm.1,sm.2,?_⟩
  let R := fun (q r : ℕ) => g.n < r ∨ q=r ∧ q ≤ g.d ∨ g.d < q ∧ q ≤ r
  have keep (q r : ℕ) (a : α) (h : R q r) : R (g.step q a) (g.f r a) := by
    have grow := ok.up r a
    unfold R at *
    unfold step
    split
    · by_cases eq : q=r
      · subst q; omega
      omega
    split_ifs <;> omega
  have track (w : List α) : R (w.foldl g.step 0) (w.foldl g.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩)
    | append_singleton w z ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ _ ih
  intro w live ne
  change w.foldl g.step 0 ≠ g.d
  have h := track w
  unfold R at h
  omega

def atQ (w : List α) (i q : ℕ) : Prop := (w.take i).foldl g.step 0=q
variable {w : List α} {i j q e r D P p s : ℕ} {t : α → ℕ}

lemma one (h : g.atQ w i q) (hi : i < w.length) :
    g.atQ w (i+1) (g.step q w[i]) := by
  unfold atQ at *
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,h]
  rfl

lemma front (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D)
    (l : First w g.C g.A P) : g.atQ w (P+1) (g.A+1) := by
  have := ok.start
  have := ok.room
  have := ok.order
  have := ok.pos
  have len := ready.len
  have pre : g.atQ w g.A g.A := by
    apply segment w g.step (fun i => i) 0 g.A rfl (by omega) (by omega)
    intro i _ hi hi'
    unfold step
    by_cases low : i < g.d
    · rw [if_pos low,ready.pre i hi' low]
      omega
    split_ifs <;> omega
  have stall : g.atQ w P g.A := by
    apply segment w g.step (fun _ => g.A) g.A P pre l.le l.lt.le
    intro k ik kj hk
    unfold step
    rw [if_neg (by omega),if_pos ⟨rfl,l.prior k hk ik kj⟩]
  have go := g.one stall l.lt
  unfold step at go
  rwa [if_neg (by omega),if_neg (fun b => b.2 l.hit),if_neg (by omega),if_neg (by omega),if_pos (by omega)] at go

def seen (w : List α) (s q : ℕ) :=
  g.A+g.δ ≤ q ∧ q < g.W ∧ ∃ h : q+s < w.length, g.mask q w[q+s]

lemma walk (ok : g.Ok) (h : g.atQ w (i+s) i) (ij : i ≤ j)
    (ai : g.A < i) (jn : j ≤ g.W) (hw : j+s ≤ w.length)
    (clear : ∀ q, i ≤ q → q < j → ¬g.seen w s q) : g.atQ w (j+s) j := by
  have := ok.start
  have := ok.room
  suffices out : (w.take (j+s)).foldl g.step 0 = j+s-s by simpa [atQ] using out
  apply segment w g.step (fun k => k-s) (i+s) (j+s) (by simpa [atQ] using h)
    (by omega) hw
  intro k ki kj hk
  unfold step
  rw [if_neg (by omega),if_neg (by omega),if_neg _,if_neg (by omega),if_pos (by omega)]
  · omega
  rintro ⟨l,_,b⟩
  exact clear (k-s) (by omega) (by omega) ⟨l,by omega,by
    rw [show k-s+s=k by omega]
    exact ⟨hk,b⟩⟩

lemma shift (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D) (accept : w ∈ g.lang)
    (l : First w g.C g.A P) (eq : P=g.A+s)
    (fin : First w g.F (g.W+(s+g.δ)) (g.W+e)) (any : ∃ q, g.seen w s q) :
    ∃ p q, g.seen w s p ∧ g.seen w (s+g.δ) q ∧ p < q+g.δ := by
  have := ok.start
  have := ok.room
  have := ok.order
  have := ok.pos
  have len := ready.len
  have early := fin.le
  have endT := fin.lt
  let p := Nat.find any
  have hit : g.seen w s p := Nat.find_spec any
  obtain ⟨low,high,hp,fire⟩ := hit
  have start := g.front ok ready l
  rw [eq,show g.A+s+1=g.A+1+s by omega] at start
  have prior := g.walk ok start (j:=p) (by omega) (by omega) high.le hp.le
    (fun q _ qp => Nat.find_min any qp)
  have back := g.one prior hp
  unfold step at back
  rw [if_neg (by omega),if_neg (by omega),if_pos ⟨low,high,fire⟩] at back
  by_contra! fail
  have avoid (q : ℕ) (lo : p+1-g.δ ≤ q) (_hi : q ≤ g.n) : ¬g.seen w (s+g.δ) q :=
    fun h => (show p < q+g.δ by omega).not_ge (fail p q (Nat.find_spec any) h)
  rw [show p+s+1=p+1-g.δ+(s+g.δ) by omega] at back

  have endRun := g.walk ok back (j:=g.W) (by omega) (by omega) le_rfl (by omega)
    (fun q a b => avoid _ a (by omega))
  have last : g.atQ w (g.W+e) g.W := by
    apply segment w g.step (fun _ => g.W) _ _ endRun fin.le fin.lt.le
    intro k kl kh hw
    unfold step
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos ⟨rfl,fin.prior k hw kl kh⟩]
  have clear (k : ℕ) (kl : g.W+e ≤ k) (hw : k < w.length) :
      ¬(k-e = g.W ∧ ¬g.F w[k]) := by
    rintro ⟨eq,miss⟩
    have ee : k=g.W+e := by omega
    subst k
    exact miss fin.hit
  have coast : g.atQ w (g.n+e) g.n := by
    suffices n : (w.take (g.n+e)).foldl g.step 0=g.n+e-e by simpa [atQ] using n
    apply segment w g.step (fun k => k-e) (g.W+e) (g.n+e) (by simpa [atQ] using last)
      (by omega) (by omega)
    intro k kl kh hw
    unfold step
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (clear k kl hw),if_pos (by omega)]
    omega
  have out := g.one coast (by omega)
  have good := clear (g.n+e) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at good
  unfold step at out
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg good,if_neg (by omega)] at out
  unfold atQ at out
  rw [← len,List.take_length] at out
  exact accept out

def check (w : List α) := g.Ok → w ∈ g.lang

lemma pay : Forces g.f g.n g.d 1 g.check := by
  by_cases ok : g.Ok
  · exact ⟨{g.lang},by simp,by simpa using g.safe ok,fun _ h _ => h _ (by simp)⟩
  exact Forces.pure fun _ ok' => False.elim (ok ok')
end Sweep
end GateWidth.Pretrace

open GateWidth GateWidth.Anchor GateWidth.Pretrace in
theorem op_3013_preterminal_masks {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d A E : ℕ) (C F : α → Prop) (mask : ℕ → ℕ → α → Prop) (W : ℕ → ℕ) :
    Forces f n d (E+1) (fun w =>
      ∀ e r D, Ready f t w n d e r D →
      ∀ P s δ, First w C A P → P=A+s → 0 < δ → δ ≤ E →
        d < A → A < W δ → W δ ≤ n → First w F (W δ+(s+δ)) (W δ+e) →
        (∃ p, A+δ ≤ p ∧ p < W δ ∧ ∃ h : p+s < w.length, mask δ p w[p+s]) →
        ∃ p q, (A+δ ≤ p ∧ p < W δ ∧ ∃ h : p+s < w.length, mask δ p w[p+s]) ∧
          (A+δ ≤ q ∧ q < W δ ∧ ∃ h : q+(s+δ) < w.length, mask δ q w[q+(s+δ)]) ∧
          p < q+δ) := by
  let g := fun δ => Sweep.mk f C (mask δ) n d A δ (W δ) F
  have tests := Forces.ranged (E+1) 1 (fun i => (g i).check) fun i _ => (g i).pay
  refine tests.mono (by omega) ?_
  intro w h e r D ready P s δ fst eq pos cap start order room fin any
  have ok : (g δ).Ok := ⟨ready.hf,start,order,room,pos⟩
  exact (g δ).shift ok ready (h δ (by omega) ok) fst eq fin any
