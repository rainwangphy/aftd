import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg

/-!
# jacobi_fisher_shifted_forcing

Topic: combinatorics   Node: df15da84e85e

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Commute the last lowering through all k earlier steps, turning them into k+1 lowerings with right parameter b+1. At this parameter the Jacobi factor satisfies the harmonic equation, so the square decomposition applies.

For a≥1/2 and b>0, applying Q with parameters a,b+k+1 and degree p−k to the kth Jacobi–Fisher iterate produces a nonnegative polynomial on [0,1] for all natural p,k.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1400000
lemma qcomm (a b s n : ℝ) (f : ℝ[X]) :
    Q a (b+s+1) (n-1) (Q a b n f)=Q a (b+1) (n-1) (Q a (b+s) n f) := by
  simp [Q,L,σ,τ,derivative_mul];ring
lemma repend (a b : ℝ) (k : ℕ) (n : ℝ) (f : ℝ[X]) :
    rep a b (k+1) n f=Q a b (n-k) (rep a b k n f) := by
  induction k generalizing n f with
  | zero => simp [rep]
  | succ k h =>
    rw [rep,h,rep,Nat.cast_succ,show n-(↑k+1)=n-1-↑k by ring]

lemma shifted (a b : ℝ) (p k : ℕ) :
    Q a (b+k+1) (p-(k:ℝ)) (jacobi_fisher_iterate a b p k) =
      rep a (b+1) (k+1) p (jacobi_fisher_iterate a b p 0) := by
  induction k with
  | zero => simp only [Nat.cast_zero,sub_zero,add_zero,rep]
  | succ k h =>
    rw [show jacobi_fisher_iterate a b p (k+1)=
        Q a b (p-(k:ℝ)) (jacobi_fisher_iterate a b p k) by rfl,
      Nat.cast_succ,←sub_sub,
      qcomm,←add_assoc b,h,repend a (b+1) (k+1),Nat.cast_succ,←sub_sub]

end
end JFWing
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_shifted_forcing (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (Q a (b+k+1) (p-(k:ℝ)) (jacobi_fisher_iterate a b p k)).eval x := by
  rw [JFWing.shifted]
  let e := p%2
  let m := p/2
  let f := shifted_jacobi_polynomial m b (a-1+e)
  have g : Q (a+e) (b+1+↑(0:ℕ)) m f=0 := by
    unfold f
    rw [show a-1+↑e=a+e-1 by ring,Nat.cast_zero,add_zero]
    exact (mode0 _ _ _).eq
  have h := jacobi_fisher_harmonic_nonneg a (b+1) ha (by linarith) x hx (k+1) e 0 m f g
  rw [Nat.cast_zero,add_zero,show 2*(m:ℝ)+e=p by
    exact_mod_cast (show 2*m+e=p by unfold m e;omega),JFWing.term,pow_zero,mul_one] at h
  exact h
