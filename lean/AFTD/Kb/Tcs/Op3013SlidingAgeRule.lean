import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013MobileBlankRule
import AFTD.Kb.Tcs.Op3013PostJumpDensity
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_sliding_age_rule

Topic: automata   Node: 703f1518325d

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. Experiment 86677, IN-3219.

For A+C+K+2≤n, at most 6CK factors suffice on Ready words with d−r≥K+1 and d+e≤A. Let P>A be the first F from A, let S be an F no later than A+e and put X=A+e−S. For every u with P+u<S<P+u+C and no F in [S−u,S), a G at P+C+u+X requires at least K occurrences of G in [P+C+u,P+C+u+X).
-/

namespace GateWidth.Mobile
open GateWidth.Horizon GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {F G : α → Prop}
variable {w : List α} {n d e r D A C P S K T u : ℕ}
set_option maxHeartbeats 1500000

lemma sweep (checks : checked f F G n d A C K w)
    (ready : Ready f t w n d e r D) (spare : K+1 ≤ d-r) (left : d+e ≤ A)
    (right : A+C+K+2 ≤ n) (first : First w F A P) (second : First w F (S-u) S)
    (ap : A < P) (lo : P+u < S) (hi : S < P+u+C)
    (se : S ≤ A+e) (ht : P+C+u+(A+e-S) < w.length)
    (goal : G w[P+C+u+(A+e-S)]) : K ≤ amount G w (P+C+u) (P+C+u+(A+e-S)) := by
  let δ := S-u-P
  let W := A+(C-δ)
  have dims : 0 < δ ∧ δ < C ∧ δ < e ∧ P+δ = S-u ∧ A < W ∧ W+K+2 ≤ n ∧
      S+(W-A)=P+C+u ∧ P+C+u+(A+e-S)=W+e := by unfold W δ; omega
  have test : watch f F G n d A W δ K w := by
    have h := checks (C-δ) (by omega)
    rw [show C-(C-δ)=δ by omega] at h
    exact h
  have snd : First w F (P+δ) S := by rwa [show P+δ=S-u by omega]
  have pulse : ∃ h : W+e < w.length, G w[W+e] := by
    rw [← show P+C+u+(A+e-S)=W+e by omega]
    exact ⟨ht,goal⟩
  obtain ⟨lt,hit⟩ := pulse
  have h := crowd test ready spare (by omega) (by omega) (by omega) (by omega)
    first snd (Or.inl ap) se lt hit
  rwa [show S+(W-A)=P+C+u by omega,←show P+C+u+(A+e-S)=W+e by omega] at h
end GateWidth.Mobile

open GateWidth GateWidth.Mobile GateWidth.Anchor GateWidth.Horizon in
theorem op_3013_sliding_age_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F G : α → Prop) (n d A C K : ℕ) (room : A+C+K+2 ≤ n) :
    Forces f n d (6*C*K) (fun w =>
      ∀ e r D, Ready f t w n d e r D → K+1 ≤ d-r → d+e ≤ A →
      ∀ P S u, A < P → First w F A P → First w F (S-u) S →
        P+u < S → S < P+u+C → S ≤ A+e →
        ∀ ht : P+C+u+(A+e-S) < w.length, G w[P+C+u+(A+e-S)] →
        K ≤ amount G w (P+C+u) (P+C+u+(A+e-S))) := by
  refine (Horizon.budget f F G n d A C K).mono (by exact le_of_eq (by ring)) ?_
  intro w check e r D ready spare left P S u ap first second lo hi se ht goal
  exact sweep check ready spare left room first second ap lo hi se ht goal
