import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Tcs.JacobiFisherRightComparison

/-!
# jacobi_fisher_outside_nonneg

Topic: combinatorics   Node: 5098df574640

Provenance: original. Related work: OP-3727. Partial result on the Jacobi iterate question raised here from arXiv:2612.17520, Section 4. A shifted extra lowering has nonnegative output by harmonic square decomposition. Apply the differential comparison on the right interval and reflect it onto the left interval, using the two known endpoint values.

For a≥1/2, b>0, integer p≥2, natural k<p and x in [0,1], the kth Jacobi–Fisher iterate is nonnegative under the following two-interval condition. Set z=(a+b+k+1)x−a and let t=x for z≥0 and t=1−x otherwise. Require (|z|+t)²−max(0,t−|z|)²≥4x(1−x)(p−k−1)(p+a+b+1). It starts at X^e times the square of the degree floor(p/2) shifted Jacobi polynomial of parameters b,a−1+e, where e is the parity of p. The step at remaining degree n is Q at a,b,n.
-/

open Polynomial JF

set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_outside_nonneg (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (hp : 2≤p) (hk : k<p) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1)
    (hd : let z := (a+b+k+1)*x-a
          4*x*(1-x)*((p-(k:ℝ)-1)*(p+a+b+1)) ≤
            if 0≤z then JFWing.cover x z else JFWing.cover (1-x) (-z)) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval x := by
  let B := b+k+1
  let q := (p:ℝ)-k
  let f := jacobi_fisher_iterate a b p k
  have pb : 0<B := by unfold B; positivity
  have pa : 0<a := by linarith
  have pq : 1≤q := by
    unfold q; rw [le_sub_iff_add_le];exact_mod_cast (by omega : 1+k≤p)
  obtain ⟨h0,h1⟩ := jacobi_fisher_endpoints_nonneg a b pa hb p hp k hk.le
  have h : ∀ t∈Set.Icc (0:ℝ) 1, 0≤(JF.Q a B q f).eval t := jacobi_fisher_shifted_forcing a b ha hb p k
  dsimp only at hd
  rw [show (p:ℝ)+a+b+1=q+a+B by unfold q B;ring,
    show a+b+(k:ℝ)+1=a+B by unfold B;ring] at hd
  by_cases e : 0≤(a+B)*x-a
  · rw [if_pos e] at hd
    exact jacobi_fisher_right_comparison a B q pa pb pq f h1 h x hx (sub_nonneg.mp e) hd
  rw [if_neg e] at hd
  have m : 0≤(f.comp (1-X)).eval (1-x) := by
    apply jacobi_fisher_right_comparison B a q pb pa pq
    · simpa [eval_comp,f] using h0
    · intro t ht
      rw [←JF.mirror_Q,eval_comp,eval_sub,eval_one,eval_X]
      exact h _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    · exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
    · linarith only [e]
    rw [show (B+a)*(1-x)-B= -((a+B)*x-a) by ring]
    change 4*x*(1-x)*((q-1)*(q+a+B)) ≤ _ at hd
    linarith only [hd]
  simpa [f,eval_comp] using m
