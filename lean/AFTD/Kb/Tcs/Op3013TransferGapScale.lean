import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013MobileBlankRule
import AFTD.Kb.Tcs.Op3013PostJumpDensity
import AFTD.Kb.Tcs.Op3013PreterminalMasks
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013ProgressBaseCover

/-!
# op_3013_transfer_gap_scale

Topic: automata   Node: 2a7baa2fe400

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3219, mobile.md, experiment 87128. Uses the repeated pulse gate of op_3013_mobile_blank_rule and a variable jump version of op_3013_preterminal_masks.

Fix predicates F,G and sites A,B,W as functions of δ from 1 to E. At most 7(E+1) admissible factors force the following on Ready words with d−r≥2, d+δ+1≤A, A+B<W and W+3≤n. Suppose the first G at or after W+δ is at W+e, and the first F at or after A is at P=A+g with 0<g≤B. Then e−δ<g+B. In particular the entire interval from A to A+B must have one color under two polarities if the later wait is at least 2B. B is unrestricted by the suffix budget.
-/

namespace GateWidth.Bend
open GateWidth.Anchor
open scoped Classical
variable {α : Type}
set_option maxHeartbeats 1400000

structure Reset (α : Type) where
  f : ℕ → α → ℕ
  C : α → Prop
  B : ℕ
  n : ℕ
  d : ℕ
  A : ℕ
  δ : ℕ
  W : ℕ
  F : α → Prop

namespace Reset
variable (g : Reset α)

noncomputable def step (q : ℕ) (a : α) :=
  if q < g.d then min (g.d+1) (g.f q a)
  else if g.A ≤ q ∧ q ≤ g.A+g.B ∧ g.C a then g.A+1-g.δ
  else if q=g.W ∧ ¬g.F a then q
  else if q < g.n then q+1 else g.d

def lang : Language α := {w | w.foldl g.step 0 ≠ g.d}

structure Ok : Prop where
  up : ∀ q a, q+1 ≤ g.f q a
  start : g.d+g.δ+1 ≤ g.A
  order : g.A+g.B < g.W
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

lemma hit (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D) (accept : w ∈ g.lang)
    (l : First w g.C g.A P) (pos : g.A < P) (early : P ≤ g.A+g.B)
    (room : P+g.B+g.δ ≤ g.A+e)
    (fin : First w g.F (g.W+g.δ) (g.W+e))
    (avoid : ∀ i, ∀ hi : i < w.length, P+g.δ ≤ i → i ≤ g.A+e → ¬ g.C w[i]) : False := by
  have := ok.start
  have := ok.room
  have := ok.order
  have := ok.pos
  have len := ready.len
  have atP := l.lt
  have pre : g.atQ w P P := by
    apply segment w g.step (fun i => i) 0 P rfl (Nat.zero_le _) atP.le
    intro i _ hi hi'
    unfold step
    by_cases low : i < g.d
    · rw [if_pos low,ready.pre i hi' low]
      omega
    rw [if_neg low,if_neg _,if_neg (by omega),if_pos (by omega)]
    exact fun h => l.prior i hi' h.1 hi h.2.2
  have back := g.one pre atP
  unfold step at back
  rw [if_neg (by omega),if_pos ⟨pos.le,early,l.hit⟩] at back
  let s := P-g.A+g.δ
  have lag : g.A+s=P+g.δ := by unfold s; omega
  have run : g.atQ w (g.W+s) g.W := by
    suffices hn : (w.take (g.W+s)).foldl g.step 0=g.W+s-s by simpa [atQ] using hn
    have init : (w.take (P+1)).foldl g.step 0=P+1-s := by
      rw [show P+1-s=g.A+1-g.δ by omega]
      exact back
    apply segment w g.step (fun k => k-s) (P+1) (g.W+s) init (by omega) (by omega)
    intro k kl kh hk
    unfold step
    rw [if_neg (by omega),if_neg _,if_neg (by omega),if_pos (by omega)]
    · omega
    rintro ⟨lo,hi,yes⟩
    exact avoid k hk (by omega) (by omega) yes
  have last : g.atQ w (g.W+e) g.W := by
    apply segment w g.step (fun _ => g.W) _ _ run (by omega) fin.lt.le
    intro k kl kh hw
    unfold step
    rw [if_neg (by omega),if_neg (by omega),
      if_pos ⟨rfl,fin.prior k hw (by omega) kh⟩]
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
    rw [if_neg (by omega),if_neg (by omega),
      if_neg (clear k kl hw),if_pos (by omega)]
    omega
  have out := g.one coast (by omega)
  have good := clear (g.n+e) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at good
  unfold step at out
  rw [if_neg (by omega),if_neg (by omega),
    if_neg good,if_neg (by omega)] at out
  unfold atQ at out
  rw [← len,List.take_length] at out
  exact accept out

def check (w : List α) := g.Ok → w ∈ g.lang

lemma pay : Forces g.f g.n g.d 1 g.check := by
  by_cases ok : g.Ok
  · exact ⟨{g.lang},by simp,by simpa using g.safe ok,fun _ h _ => h _ (by simp)⟩
  exact Forces.pure fun _ ok' => False.elim (ok ok')
end Reset
end GateWidth.Bend


namespace GateWidth.Bend
open GateWidth.Horizon GateWidth.Anchor GateWidth.Mobile
open scoped Classical

lemma none {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {F G : α → Prop}
    {w : List α} {n d e r D A W P δ : ℕ}
    (checks : watch f F G n d A W δ 1 w) (ready : Ready f t w n d e r D)
    (spare : 2 ≤ d-r) (left : d+δ+1 ≤ A) (right : W+3 ≤ n) (order : A < W)
    (jump : 0 < δ) (first : First w F A P) (pos : A < P)
    (last : First w G (W+δ) (W+e)) :
    ∀ i, ∀ hi : i < w.length, P+δ ≤ i → i ≤ A+e → ¬ F w[i] := by
  intro i hi low high hit
  obtain ⟨S, si, second⟩ := find_first w F (P+δ) i low hi hit
  have many := crowd checks ready spare left right order jump first second
    (Or.inl pos) (si.trans high) last.lt last.hit
  unfold amount at many
  obtain ⟨q, hq⟩ := Finset.card_pos.mp many
  obtain ⟨rangeQ, hq, goal⟩ := Finset.mem_filter.mp hq
  obtain ⟨lo, upper⟩ := Finset.mem_Ico.mp rangeQ
  have start := second.le
  exact last.prior q hq (by omega) upper goal

end GateWidth.Bend

open GateWidth GateWidth.Mobile GateWidth.Bend GateWidth.Anchor in
theorem op_3013_transfer_gap_scale {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F G : α → Prop) (n d E : ℕ) (A B W : ℕ → ℕ) :
    Forces f n d (7*(E+1)) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 2 ≤ d-r →
      ∀ δ, 0 < δ → δ ≤ E → d+δ+1 ≤ A δ → A δ+B δ < W δ → W δ+3 ≤ n →
      First w G (W δ+δ) (W δ+e) →
      ∀ P, First w F (A δ) P → A δ < P → P ≤ A δ+B δ → A δ+e < P+B δ+δ) := by
  let g := fun δ => Reset.mk f F (B δ) n d (A δ) δ (W δ) G
  have pool := Forces.ranged (E+1) (2*(3*(1*1)))
    (fun δ => watch f F G n d (A δ) (W δ) δ 1)
    (fun _ _ => buy _ _ _ _ _ _ _ _ _)
  have resets := Forces.ranged (E+1) 1 (fun δ => (g δ).check) (fun δ _ => (g δ).pay)
  refine (pool.joint resets).mono (by omega) ?_
  rintro w ⟨tests,pay⟩ e r D ready spare δ pos cap left order right last P first ap endP
  by_contra! le
  have avoid := GateWidth.Bend.none (tests δ (by omega)) ready spare left right
    (by omega) pos first ap last
  have ok : (g δ).Ok := ⟨ready.hf,left,order,by dsimp [g]; omega,pos⟩
  exact (g δ).hit ok ready (pay δ (by omega) ok) first ap endP le last avoid
