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
import AFTD.Kb.Tcs.Op3013TransferGapScale

/-!
# op_3013_moving_release

Topic: automata   Node: c72f5c1dc8e2

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87272. Uses op_3013_mobile_blank_rule and the site dependent resets of op_3013_transfer_gap_scale with a later search starting relative to the first hit.

Allow K prescribed triples A<W, δ>0 with d+δ+1≤A and W+4≤n. At cost 25K force the following for each Ready word with d−r≥2. If the first hit from A is at P>A and the first hit from P+(W−A+δ) is at W+e, then P<W and a hit occurs strictly between A+e and P+(W−A+δ).
-/

namespace GateWidth.Bend.Reset
open GateWidth.Anchor
open scoped Classical
variable {α : Type} (g : Reset α) {w : List α} {e r D P : ℕ} {t : α → ℕ}
set_option maxHeartbeats 1800000
lemma delayed (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D) (accept : w ∈ g.lang)
    (l : First w g.C g.A P) (pos : g.A < P) (early : P ≤ g.A+g.B)
    (fin : First w g.F (g.W+(P-g.A+g.δ)) (g.W+e))
    (avoid : ∀ i, ∀ hi : i < w.length, P+g.δ ≤ i → i < g.W+(P-g.A+g.δ) →
      ¬ g.C w[i]) : False := by
  have fl := fin.le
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

end GateWidth.Bend.Reset
namespace GateWidth.Offset
open scoped Classical
open Anchor Mobile Horizon Bend
variable {α : Type} {f : ℕ → α → ℕ} {F : α → Prop} {n d A W δ P e r D : ℕ}
  {t : α → ℕ} {w : List α}
set_option maxHeartbeats 1800000

lemma paired (checks : watch f F (fun _ => True) n d A (A+1) δ 1 w)
    (ready : Ready f t w n d e r D) (spare : 2 ≤ d-r)
    (left : d+δ+1 ≤ A) (right : A+4 ≤ n) (jump : 0 < δ)
    (l : First w F A P) (later : First w F (P+δ) (A+e)) :
    P=A ∧ P+δ=A+e := by
  have ap := l.le
  have last := later.le
  have len := ready.len
  by_contra! fail
  have many := crowd checks ready spare left (by omega) (by omega) jump l later (by omega)
    le_rfl (by omega) trivial
  unfold amount at many
  rw [show A+e+(A+1-A)=A+1+e by omega,Finset.Ico_self] at many
  simp at many

def probes (f : ℕ → α → ℕ) (F : α → Prop) (n d A W δ : ℕ) (w : List α) :=
  let j := W-A+δ
  watch f F F n d A W δ 1 w ∧
  (Reset.mk f F (W-A-1) n d A δ W F).check w ∧
  watch f F (fun _ => True) n d W (W+1) j 1 w ∧
  watch f F (fun _ => True) n d W (W+1) (j-1) 1 w ∧
  watch f F (fun _ => True) n d (W-1) (W-1+1) (j-1) 1 w

lemma purchase (f : ℕ → α → ℕ) (F : α → Prop) (n d A W δ : ℕ) :
    Forces f n d 25 (probes f F n d A W δ) := by
  let j := W-A+δ
  exact (buy f F F n d A W δ 1).joint
    ((Reset.mk f F (W-A-1) n d A δ W F).pay.joint
      ((buy f F (fun _ => True) n d W (W+1) j 1).joint
        ((buy f F (fun _ => True) n d W (W+1) (j-1) 1).joint
          (buy f F (fun _ => True) n d (W-1) (W-1+1) (j-1) 1))))

lemma force (tests : probes f F n d A W δ w) (ready : Ready f t w n d e r D)
    (spare : 2 ≤ d-r) (left : d+δ+1 ≤ A) (right : W+4 ≤ n) (order : A < W)
    (jump : 0 < δ) (l : First w F A P) (pos : A < P)
    (last : First w F (P+(W-A+δ)) (W+e)) :
    P < W ∧ (∃ i, ∃ hi : i < w.length, A+e < i ∧ i < P+(W-A+δ) ∧ F w[i]) := by
  obtain ⟨watches,pay,here,minus,early⟩ := tests
  have len := ready.len
  have lp := last.le
  have pw : P < W := by
    by_contra! le
    have fromW : First w F W P :=
      ⟨le,l.lt,l.hit,fun i hi lo high => l.prior i hi (by omega) high⟩
    obtain ⟨eq,tie⟩ := paired here ready spare (by omega) right (by omega) fromW last
    have prev : W+e-1 < w.length := by omega
    by_cases on : F w[W+e-1]
    · have l' : First w F (W-1) P :=
        ⟨by omega,l.lt,l.hit,fun i hi lo high => l.prior i hi (by omega) high⟩
      have r' : First w F (P+(W-A+δ-1)) (W-1+e) := by
        rw [show W-1+e=W+e-1 by omega]
        exact ⟨by omega,prev,on,fun i hi lo high => by omega⟩
      have := paired early ready spare (by omega) (by omega) (by omega) l' r'
      omega
    have r' : First w F (P+(W-A+δ-1)) (W+e) := by
      refine ⟨by omega,last.lt,last.hit,?_⟩
      intro i hi lo high
      have ix : i=W+e-1 := by omega
      subst i
      exact on
    have := paired minus ready spare (by omega) right (by omega) fromW r'
    omega
  have before (i : ℕ) (hi : i < w.length) (lo : P+δ ≤ i) (up : i ≤ A+e) :
      ¬F w[i] := by
    intro hit
    obtain ⟨S,si,later⟩ := find_first w F (P+δ) i lo hi hit
    have many := crowd watches ready spare left (by omega) order jump l later (Or.inl pos)
      (si.trans up) last.lt last.hit
    unfold amount at many
    obtain ⟨q,hq⟩ := Finset.card_pos.mp many
    obtain ⟨rangeQ,hq,goal⟩ := Finset.mem_filter.mp hq
    obtain ⟨loq,upq⟩ := Finset.mem_Ico.mp rangeQ
    have := later.le
    exact last.prior q hq (by omega) upq goal
  refine ⟨pw,?_⟩
  by_contra! no
  let g := Reset.mk f F (W-A-1) n d A δ W F
  have ok : g.Ok := ⟨ready.hf,left,by dsimp [g]; omega,by dsimp [g]; omega,jump⟩
  have fin : First w F (W+(P-A+δ)) (W+e) := by
    rw [show W+(P-A+δ)=P+(W-A+δ) by omega]
    exact last
  apply g.delayed ok ready (pay ok) l pos (by dsimp [g]; omega) fin
  intro i hi lo up
  change P+δ ≤ i at lo
  change i < W+(P-A+δ) at up
  by_cases old : i ≤ A+e
  · exact before i hi lo old
  exact no i hi (by omega) (by omega)
end GateWidth.Offset

open GateWidth GateWidth.Anchor GateWidth.Offset in

theorem op_3013_moving_release {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop)
    (n d K : ℕ) (A W δ : ℕ → ℕ) :
    Forces f n d (K*25) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 2 ≤ d-r →
      ∀ k, k < K → d+δ k+1 ≤ A k → W k+4 ≤ n → A k < W k → 0 < δ k →
      ∀ P, First w F (A k) P → A k < P →
      First w F (P+(W k-A k+δ k)) (W k+e) →
      P < W k ∧ (∃ i, ∃ hi : i < w.length, A k+e < i ∧ i < P+(W k-A k+δ k) ∧ F w[i])) := by
  have tests := Forces.ranged K 25 (fun k => Offset.probes f F n d (A k) (W k) (δ k))
    (fun k _ => purchase f F n d _ _ _)
  refine tests.mono le_rfl ?_
  intro w h e r D ready spare k hk left right order jump P l pos last
  exact Offset.force (h k hk) ready spare left right order jump l pos last
