import AFTD.Prelude
import AFTD.Kb.Tcs.DpsMultigraph
import AFTD.Kb.Tcs.DpsInc

/-!
# dps_local_density

Topic: algorithms   Node: df314f7122f3

Provenance: formalization of a published result. Source: arXiv:2612.50921 Definition 1.2, Section 13, Appendix D.2

The local density D(x) at vertex x in a multigraph G with frequencies f : E → ℕ is the sum over all edges e incident to x of 1/f(e).
-/

/-- Local density D(x) = ∑_{e ∋ x} 1/f(e) at vertex x. -/
noncomputable def dps_local_density {V E : Type*} [Fintype E] (G : DpsMultigraph V E) (f : E → ℕ) (x : V) : ℝ := open Classical in ∑ e ∈ Finset.univ.filter (fun e => dps_inc G e x), (1 / (f e : ℝ))
