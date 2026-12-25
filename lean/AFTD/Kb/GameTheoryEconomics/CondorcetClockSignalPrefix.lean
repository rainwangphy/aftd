import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_signal_prefix

Topic: social_choice   Node: 4aca6f32582f

Provenance: helper lemma. IN-2737, OP-4157. For condorcet_clock_private_drift and the companion shared echo estimate. See state/campaigns/condorcet_four_tools/clock_residual.md, experiments 77748, 77758 and 77759.

Write V for the private prefix plus the probability of taking a common trigger. For finite clock histories V is nondecreasing, and the prefix less the common survival times private credit and the extra inactive contribution covers the initial trigger times common loss plus all increases of V weighted by remaining common loss.
-/

namespace ClockEcho
open Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

lemma trigger_mono (x y z d e f a b c : ℝ)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (zp : 0 ≤ z)
    (dp : 0 ≤ d) (ep : 0 ≤ e) (fp : 0 ≤ f)
    (da : d ≤ a) (eb : e ≤ b) (fc : f ≤ c) :
    joint x y z d e f ≤ joint x y z a b c := by
  have an := dp.trans da
  have bn := ep.trans eb
  have cn := fp.trans fc
  unfold joint cross
  gcongr

lemma trigger_step (h x y z a b c : ℝ)
    (hp : 0 < h) (hs : h ≤ 1)
    (ap : 0 ≤ a) (bp : 0 ≤ b) (cp : 0 ≤ c)
    (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z) :
    let val := joint x y z a b c
    0 ≤ x*y*z-val ∧ val ≤ h*(x*y*z-val) +
      joint ((1-h)*x+h*a) ((1-h)*y+h*b) ((1-h)*z+h*c) a b c := by
  obtain ⟨u,up,rfl⟩ := exists_nonneg_add_of_le ax
  obtain ⟨v,vp,rfl⟩ := exists_nonneg_add_of_le by'
  obtain ⟨w,wp,rfl⟩ := exists_nonneg_add_of_le cz
  dsimp only [joint,cross]
  constructor
  · ring_nf
    positivity
  · have t : 0 ≤ h^2*((a*v*w+b*w*u+c*u*v)/3+(3-h)*u*v*w/4) := by
      have hh : 0 ≤ 3-h := by linarith
      positivity
    linarith only [t]

lemma trigger_repr (x z : ℕ → Fin 4 → ℝ) (k : ℕ) :
    let a := fun i : Fin 4 => ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    x k 1*x k 2*x k 3-ClockPrivate.I (a 1) (a 2) (a 3) k =
      joint (x k 1) (x k 2) (x k 3) (z k 1) (z k 2) (z k 3) := by
  dsimp only [ClockPrivate.I,ClockPrivate.A,ClockPrivate.B,joint,cross]
  ring

end
end ClockEcho

open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem condorcet_clock_signal_prefix
    (h : ℝ) (pos : 0 < h) (small : h ≤ 1) (k : ℕ)
    (x z : ℕ → Fin 4 → ℝ)
    (start : x 0 0 = 1)
    (bounds : ∀ j ≤ k, ∀ i, 0 ≤ z j i ∧ z j i ≤ x j i)
    (inactive : ∀ j < k, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < k, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let P := fun i => x i 1*x i 2*x i 3
    let Q := fun i => z i 1*z i 2*z i 3
    let input := fun i : Fin 4 =>
      ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    let T := fun i => P i-ClockPrivate.I (input 1) (input 2) (input 3) i
    let I := fun j => ClockPrivate.total h j (input 1) (input 2) (input 3)
    let M := ∑ j ∈ Finset.range k, h*z j 0*(T j-Q j)
    let V := fun i => I i + T i
    (∀ j < k, V j ≤ V (j+1)) ∧
    (1-x k 0)*T 0 + ∑ j ∈ Finset.range k, (x (j+1) 0-x k 0)*(V (j+1)-V j) ≤
      ClockReserve.fast h x z k-x k 0*I k-M := by
  intro P Q input T I M V
  have te (j) : T j = ClockEcho.joint (x j 1) (x j 2) (x j 3) (z j 1) (z j 2) (z j 3) :=
    ClockEcho.trigger_repr x z j
  have ie (j) : I (j+1) = I j+h*(P j-T j) := by
    unfold I ClockPrivate.total T
    rw [sum_range_succ]
    ring
  have valid (j) (hj : j < k) : 0 ≤ P j-T j ∧ V j ≤ V (j+1) := by
    have l (i) := (bounds j hj.le i).1
    have u (i) := (bounds j hj.le i).2
    have v (i) := (bounds (j+1) hj i).1.trans (bounds (j+1) hj i).2
    obtain ⟨a,b⟩ := ClockEcho.trigger_step _ _ _ _ _ _ _ pos small (l 1) (l 2) (l 3) (u 1) (u 2) (u 3)
    have r := ClockEcho.trigger_mono _ _ _ _ _ _ _ _ _ (v 1) (v 2) (v 3) (l 1) (l 2) (l 3)
      (inactive j hj 1) (inactive j hj 2) (inactive j hj 3)
    simp only [← te] at b
    rw [← te] at r
    rw [← nextTick j hj 1,← nextTick j hj 2,← nextTick j hj 3] at b
    refine ⟨by rw [te]; exact a,?_⟩
    unfold V
    rw [ie]
    unfold P
    linarith only [b,r]
  refine ⟨fun j hj => (valid j hj).2,?_⟩
  let G := fun j => x j 0*I j+(x k 0-x j 0)*V j
  have one (j) (hj : j < k) :
      G (j+1)-G j+(x (j+1) 0-x k 0)*(V (j+1)-V j)+h*z j 0*(T j-Q j) ≤
      h*((∏ i, x j i) - ∏ i, z j i) := by
    have gain := mul_nonneg (sq_nonneg h)
      (mul_nonneg (sub_nonneg.mpr (bounds j hj.le 0).2) (valid j hj).1)
    dsimp only [G]
    simp only [nextTick j hj 0,Fin.prod_univ_succ]
    unfold V
    rw [ie]
    unfold P Q at *
    norm_num
    simp only [show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) by rfl]
    linarith only [gain]
  have a := sum_le_sum (s:=range k) fun j hj => one j (mem_range.mp hj)
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub] at a
  have iz : I 0 = 0 := by simp [I,ClockPrivate.total]
  have gz : G 0 = (x k 0-1)*T 0 := by simp [G,V,iz,start]
  have gk : G k = x k 0*I k := by simp [G]
  rw [gz,gk] at a
  unfold ClockReserve.fast M
  linarith only [a]
