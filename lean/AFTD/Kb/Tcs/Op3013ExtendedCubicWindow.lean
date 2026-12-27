import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual

/-!
# op_3013_extended_cubic_window

Topic: automata   Node: 372f444a8f0e

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Extension of the overlapping windows of op_3013_cubic_suffix_agreement for adaptive terminal exits.

For d<n, an advancing natural counter, natural letter labels and a Boolean test b, fix e=i+1 and M=n−d−1. At most 400 times quota(M,i) admissible factors force the following on every Ready word with D>0, x=d−r≥128, 2e≤M, e³≤Mx² and terminal label in [r,d]. The terminal label equals r, and b agrees with its terminal value on all positions from n−⌊e/128⌋ through n+D.
-/

namespace GateWidth.Color
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}

def EarlierLocal (f : ℕ → α → ℕ) (t : α → ℕ) (n d e : ℕ) (b : α → Bool) (w : List α) :=
  ∀ (r D : ℕ), Ready f t w n d e r D → 0 < D → 128 ≤ d-r →
    2*e ≤ n-(d+1) → e^3 ≤ (n-(d+1))*(d-r)^2 →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    t w[n+D] = r ∧ ∀ p, ∀ hp : p < w.length, n ≤ p+e/128 → p ≤ n+D → b w[p] = b w[n+D]

lemma cubic_near_bound (M e x : ℕ) (ep : 0 < e)
    (cube : e^3 ≤ M*x^2) (near : M < 3*e) : e ≤ 2*x := by
  have top : e^2 ≤ 3*x^2 := by
    apply Nat.le_of_mul_le_mul_left _ ep
    calc
      e*e^2 = e^3 := by ring
      _ ≤ M*x^2 := cube
      _ ≤ 3*e*x^2 := Nat.mul_le_mul_right _ near.le
      _ = e*(3*x^2) := by ring
  by_contra! more
  have bot : 4*x^2 ≤ e^2 := by
    calc
      4*x^2 = 2*x*(2*x) := by ring
      _ ≤ e*e := Nat.mul_self_le_mul_self more.le
      _ = e^2 := by ring
  have hp : 0 < e^2 := by positivity
  omega

set_option maxHeartbeats 2600000

lemma earlier_local_force (rule : ColorRule f t n d) (hd : d < n) (b : α → Bool) (i : ℕ) :
    Forces f n d (400*quota (n-(d+1)) i) (EarlierLocal f t n d (i+1) b) := by
  let M := n-(d+1)
  let K := quota M i
  let e := i+1
  let A := n-e/128
  let C := if M < 3*e then e/128 else 0
  let H := e/(8*K)+2+C
  let S := 2*H+1
  let L (j : ℕ) := A-e+j*(H-1)
  let Q (j : ℕ) (w : List α) :=
    d+1 ≤ L j → L j+H ≤ n-S+1 → H+1 ≤ e → d+1+e ≤ L j+H → S+1 ≤ d →
      Constant f t n d (L j) H S e b w ∧ Equal f t n d (L j) H S e w
  have kh : 1 ≤ K := by unfold K quota; omega
  have hh : e/(8*K)+2 ≤ H := Nat.le_add_right _ _
  have hh2 : 2 ≤ H := (Nat.le_add_left _ _).trans hh
  have each (j : ℕ) (_ : j < 16*K+1) : Forces f n d 18 (Q j) := by
    by_cases legal : d+1 ≤ L j ∧ L j+H ≤ n-S+1 ∧ H+1 ≤ e ∧ d+1+e ≤ L j+H ∧ S+1 ≤ d
    · obtain ⟨dl,ls,he,de,sd⟩ := legal
      exact (rule (L j) H S e b (by omega) le_rfl dl ls he de sd).mono le_rfl
        fun _ h _ _ _ _ _ => h
    exact Forces.pure fun _ a c g l m => False.elim (legal ⟨a,c,g,l,m⟩)
  refine (Forces.ranged _ _ _ each).mono ?_ ?_
  · change (16*K+1)*18 ≤ 400*K
    omega
  intro w all r D ready pos big mid cube hw rt td
  have len := ready.len
  have eq := ready.eqn
  have hr := ready.hr
  have he : e = i+1 := rfl
  have mm : M = n-(d+1) := rfl
  have ha : A = n-e/128 := rfl
  have size : e ≤ K*(d-r) := (quota_bound M i (d-r) (by unfold M; omega) cube).2
  have small : 8*(e/(8*K)) ≤ d-r := by
    apply Nat.le_of_mul_le_mul_left _ kh
    calc
      K * (8*(e/(8*K))) = e/(8*K)*(8*K) := by ring
      _ ≤ e := Nat.div_mul_le_self _ _
      _ ≤ _ := size
  have hc : 64*C ≤ d-r ∧ d+1+e ≤ A-e+H := by
    have hC : C+2 ≤ H := by unfold H; omega
    by_cases near : M < 3*e
    · have := cubic_near_bound M e (d-r) (by omega) cube near
      have hc : C=e/128 := if_pos near
      omega
    have hc : C=0 := if_neg near
    omega
  have hsmall : 3*H+2 ≤ d-r ∧ H+1 ≤ e ∧ S+1 ≤ d-r := by
    unfold S H
    omega
  have locate (z : ℕ) (hz : z ≤ D+e/128) :
      ∃ j, L j ≤ A-e+z ∧ A-e+z+1 < L j+H ∧
        Constant f t n d (L j) H S e b w ∧ Equal f t n d (L j) H S e w := by
    let j := z/(H-1)
    have lo : j*(H-1) ≤ z := Nat.div_mul_le_self _ _
    have hi : z < (j+1)*(H-1) := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ z (by omega)
    have cap : D+e/128 < 16*K*(H-1) := by
      have base : e < 8*K*(e/(8*K)+1) := Nat.lt_mul_div_succ e (by omega)
      have scale := Nat.mul_le_mul_left (8*K) (show e/(8*K)+1 ≤ H-1 by omega)
      rw [show 16*K*(H-1)=2*(8*K*(H-1)) by ring]
      omega
    have jb : j < 16*K+1 := by
      by_contra! bad
      have := Nat.mul_le_mul_right (H-1) (show 16*K ≤ j by omega)
      omega
    rw [Nat.succ_mul] at hi
    have l : L j = A-e+j*(H-1) := rfl
    refine ⟨j,by omega,by omega,all j jb (by omega) ?_ (by omega) (by omega) (by omega)⟩
    unfold S
    omega
  obtain ⟨j,jl,jr,_,endpt⟩ := locate (D+e/128) le_rfl
  have term := endpt r D ready hsmall.2.2 (by omega) (by omega) hw rt td
  have hn : A < w.length := by omega
  have same (z : ℕ) (hz : z ≤ D+e/128) (hwz : A+z < w.length) : b w[A+z] = b w[A] := by
    induction z with
    | zero => rfl
    | succ z ih =>
      obtain ⟨l,lo,hi,cons,_⟩ := locate z (by omega)
      have prev := ih (by omega) (by omega)
      have step := cons r D ready hsmall.2.2 (A+z) (A+(z+1)) (by omega) hwz
        (by omega) (by omega) (by omega)
      exact step.symm.trans prev
  refine ⟨term,?_⟩
  intro p hp np pt
  have left : A ≤ p := by omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le left
  have fin : A+(D+e/128) = n+D := by omega
  have last : b w[n+D] = b w[A] := by
    simpa only [fin] using same (D+e/128) le_rfl (by omega)
  exact (same z (by omega) hp).trans last.symm

end GateWidth.Color

theorem op_3013_extended_cubic_window {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (b : α → Bool) (i : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (400*GateWidth.Color.quota (n-(d+1)) i) (fun w =>
      ∀ (r D : ℕ), GateWidth.Ready f t w n d (i+1) r D → 0 < D → 128 ≤ d-r →
        2*(i+1) ≤ n-(d+1) → (i+1)^3 ≤ (n-(d+1))*(d-r)^2 →
        ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
        t w[n+D] = r ∧ ∀ p, ∀ hp : p < w.length,
          n ≤ p+(i+1)/128 → p ≤ n+D → b w[p] = b w[n+D]) := by
  exact GateWidth.Color.earlier_local_force
    (op_3013_consecutive_window_rule f t n d hd hf) hd b i
