import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013MobileBlankRule
import AFTD.Kb.Tcs.Op3013CrowdedMarkerReduction
import AFTD.Kb.Tcs.Op3013PostJumpDensity
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual

/-!
# op_3013_progression_windows

Topic: automata   Node: 3b12a058c92b

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3219, mobile.md, experiment 86722.

For each positive k, if A+kE<C and C+K+2≤n, at most 6(E+1)kK admissible factors force sliding K-predecessor windows on Ready words with e≤E, K+1≤d−r and d+e≤A. Let P>A be the first F from A and S a later F by A+e with U preceding blanks. Write J=C+e−k(S−P), X=A+e−S. Whenever G occurs in [J+j,C+e), at least K copies occur immediately before J+j within length X for j≤(k−1)(U+1), or within X+floor(j/k) thereafter.
-/

namespace GateWidth.Fringe
open GateWidth.Anchor GateWidth.Horizon GateWidth.Mobile
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {F G : α → Prop}
variable {w : List α} {n d e r D A C E k K J P S T U j : ℕ}
set_option maxHeartbeats 1700000

def pad (k U j : ℕ) := if j ≤ (k-1)*(U+1) then 0 else j/k

lemma loss {u a : ℕ} (pos : 0 < k) (off : j ≤ k*u+a) (beyond : U < u) :
    j+u ≤ k*u+a+pad k U j := by
  have step (i : ℕ) : k*i = (k-1)*i + i := by
    conv => lhs; lhs; rw [show k=k-1+1 by omega]
    ring
  have st := step u
  unfold pad
  split
  · have := Nat.mul_le_mul_left (k-1) (show U+1 ≤ u from beyond)
    omega
  by_cases small : u ≤ j/k
  · omega
  have := Nat.mod_lt j pos
  have := Nat.mod_add_div j k
  have h := Nat.mul_le_mul_left (k-1) (show j/k+1 ≤ u by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  have := step (j/k)
  omega

def guards (f : ℕ → α → ℕ) (F G : α → Prop) (n d A C E k K : ℕ) (w : List α) :=
  ∀ δ<E+1, ∀ a<k, watch f F G n d A (C-k*δ+a) δ K w

lemma buy (f : ℕ → α → ℕ) (F G : α → Prop) (n d A C E k K : ℕ) :
    Forces f n d ((E+1)*(k*(2*(3*(K*1))))) (guards f F G n d A C E k K) := by
  refine Forces.ranged (E+1) _ (fun δ w =>
    ∀ a<k, watch f F G n d A (C-k*δ+a) δ K w) ?_
  intro δ _
  exact Forces.ranged k (2*(3*(K*1))) (fun a => watch f F G n d A (C-k*δ+a) δ K)
    fun _ _ => Mobile.buy _ _ _ _ _ _ _ _ _

lemma jumpSize {y u : ℕ} (ap : A < P) (sz : S ≤ A+e)
    (pos : P+u < S) (add : y+(P+u)=S) :
    0 < y ∧ y < e ∧ P+y=S-u ∧ y+u=S-P := by omega

lemma squeeze (tested : guards f F G n d A C E k K w)
    (pos : 0 < k) (room : A+k*E < C) (right : C+K+2 ≤ n)
    (ready : Ready f t w n d e r D) (se : e ≤ E) (spare : K+1 ≤ d-r) (left : d+e ≤ A)
    (ap : A < P) (first : First w F A P) (ps : P < S) (sz : S ≤ A+e)
    (gap : First w F (S-U) S) (eq : J+k*(S-P)=C+e)
    (last : First w G (J+j) T) (cap : T < C+e) :
    K ≤ amount G w (J+j-(A+e-S+pad k U j)) (J+j) := by
  let u := (T-J)/k
  let a := (T-J)%k
  have ta : T=J+k*u+a := by
    have := Nat.mod_add_div (T-J) k
    have := last.le
    unfold u a
    omega
  have ak : a < k := Nat.mod_lt _ pos
  have uu : u < S-P := by
    by_contra! h
    have := Nat.mul_le_mul_left k h
    omega
  have su : P+u < S := by omega
  let δ := S-(P+u)
  have sum : δ+(P+u)=S := Nat.sub_add_cancel su.le
  let W := C-k*δ+a
  have dims := jumpSize ap sz su sum
  have join : k*δ+k*u=k*(S-P) := by rw [←Nat.mul_add,dims.2.2.2]
  have small := Nat.mul_le_mul_left k (show δ ≤ E by omega)
  have big := Nat.mul_le_mul_left k (show 1 ≤ δ by omega)
  rw [Nat.mul_one] at big
  have fit : A < W ∧ W+K+2 ≤ n ∧ T=W+e := by unfold W; omega
  obtain ⟨R,rs,next⟩ := find_first w F (P+δ) S (dims.2.2.1.le.trans (Nat.sub_le S u)) gap.lt gap.hit
  have rr := next.le
  have bound : J+j-(A+e-S+pad k U j) ≤ R+(W-A) := by
    have := last.le
    by_cases hu : u ≤ U
    · have : S ≤ R := le_of_not_gt fun r => gap.prior _ next.lt (by omega) r next.hit
      omega
    have := loss pos (by omega : j ≤ k*u+a) (lt_of_not_ge hu)
    omega
  have cut := last.le
  apply le_trans _ (Crowd.extend last (by omega : J+j-(A+e-S+pad k U j) ≤ J+j))
  apply le_trans _ (amount_mono bound le_rfl)
  have test := tested δ (by omega) a ak
  have pulse : ∃ h : W+e < w.length, G w[W+e] := by
    rw [←fit.2.2]
    exact ⟨last.lt,last.hit⟩
  obtain ⟨ht,g⟩ := pulse
  rw [fit.2.2]
  exact Mobile.crowd test ready spare (by omega) fit.2.1 fit.1 dims.1 first next
    (Or.inl ap) (by omega) ht g
end GateWidth.Fringe

open GateWidth GateWidth.Anchor GateWidth.Horizon GateWidth.Fringe in
theorem op_3013_progression_windows {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F G : α → Prop) (n d A C E k K : ℕ) (pos : 0 < k)
    (room : A+k*E < C) (right : C+K+2 ≤ n) :
    Forces f n d (6*(E+1)*k*K) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e ≤ E → K+1 ≤ d-r → d+e ≤ A →
      ∀ P S U J, A < P → First w F A P → P < S → S ≤ A+e → First w F (S-U) S →
        J+k*(S-P)=C+e → ∀ j T, First w G (J+j) T → T < C+e →
        K ≤ amount G w (J+j-(A+e-S+pad k U j)) (J+j)) := by
  refine (Fringe.buy f F G n d A C E k K).mono (by exact le_of_eq (by ring)) ?_
  intro w tested e r D ready se spare left P S U J ap first ps sz gap eq j T last cap
  exact squeeze tested pos room right ready se spare left ap first ps sz gap eq last cap
