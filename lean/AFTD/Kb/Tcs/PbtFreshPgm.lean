import AFTD.Prelude
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_fresh_pgm

Topic: quantum   Node: 6c7f060a9334

Provenance: formalization of a published result. Source: arXiv:2612.48981 §VII.5 and Appendix E.1 Eq. (67). Standard deterministic fresh-pair pretty good measurement in general dimension, with uniform completion on the kernel. Finite spectra allow functional calculus at the support boundary.

For natural n,d and j : Fin n let S be the sum of pbt_port_signal n d k over k : Fin n, and B the real functional calculus cfc (fun x : ℝ => (Real.sqrt x)⁻¹) S, where the inverse at zero is zero. The effect pbt_fresh_pgm n d j : PbtOp n d is B * pbt_port_signal n d j * B + (n : ℂ)⁻¹ • (1 - B * S * B).
-/

open scoped MatrixOrder ComplexOrder Matrix

noncomputable def pbt_fresh_pgm (n d : ℕ) (j : Fin n) : PbtOp n d :=
  let S := ∑ k, pbt_port_signal n d k
  let B := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) S
  B * pbt_port_signal n d j * B + (n : ℂ)⁻¹ • (1 - B * S * B)
