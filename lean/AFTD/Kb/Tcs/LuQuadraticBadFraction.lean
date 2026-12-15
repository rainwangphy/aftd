import AFTD.Prelude
import AFTD.Kb.Tcs.LuQuadraticTraceNormIncidence

/-!
# lu_quadratic_bad_fraction

Topic: graphs   Node: 5fe790a4a109

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Coupled trace and Hankel tests on the prime part of a denominator.

For finite fields E/F of orders Q,q in odd characteristic, q≥5 and Q≥10^10 q^6, at most 21Q/100 elements satisfy Tr(x²)=f(Tr x,Norm x) for any prescribed F-valued function f.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

open Finset Classical in
theorem lu_quadratic_bad_fraction {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (h2 : (2:F)≠0) (hq : 5≤Fintype.card F)
    (bound : 10^10*(Fintype.card F:ℝ)^6≤Fintype.card E) (f : F → F → F) :
    100*(univ.filter fun x : E => Algebra.trace F E (x^2)=
      f (Algebra.trace F E x) (Algebra.norm F x)).card ≤ 21*Fintype.card E := by
  classical
  let A := (univ.filter fun x : E => Algebra.trace F E (x^2)=
    f (Algebra.trace F E x) (Algebra.norm F x)).card
  let Q : ℝ := Fintype.card E
  let q : ℝ := Fintype.card F
  have hp : 0 < Q := by unfold Q; positivity
  have hq' : 5 ≤ q := by unfold q;exact_mod_cast hq
  have pos : 0 < q := by linarith
  have h : (q * A - Q)^4 ≤ 36*q^10*Q^3 :=
    lu_quadratic_trace_norm_incidence (E:=E) h2 f
  have t : 100*(A:ℝ) ≤ 21*Q := by
    by_contra! ha
    have g : q*Q/100 < q*A-Q := by
      linarith only [mul_lt_mul_of_pos_left ha pos,mul_le_mul_of_nonneg_right hq' hp.le]
    have h1 := (pow_lt_pow_left₀ g (by positivity) (by decide : (4:ℕ)≠0)).trans_le h
    have u := mul_le_mul_of_nonneg_right bound (show (0:ℝ) ≤ q^4*Q^3 by positivity)
    change 10^10*q^6*(q^4*Q^3) ≤ Q*(q^4*Q^3) at u
    linarith only [h1,u,show 0 ≤ q^10*Q^3 by positivity]
  unfold Q A at t
  exact_mod_cast t
