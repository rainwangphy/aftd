import AFTD.Prelude
import AFTD.Kb.Tcs.DpsMultigraph
import AFTD.Kb.Tcs.DpsInc

/-!
# dps_is_schedule

Topic: algorithms   Node: 70e866dad739

Provenance: formalization of a published result. Source: arXiv:2612.50921 Appendix D.2 (scout/2612-50921-better-perpetual-scheduling-5-4-approximate-bamboo-garden-t.md:3991)

A schedule S : ℤ → Set E is a matching schedule if for every day t ∈ ℤ, no two distinct edges in S(t) share an endpoint.
-/

/-- A schedule S : ℤ → Set E chooses a matching on each day. -/
def dps_is_schedule {V E : Type*} (G : DpsMultigraph V E) (S : ℤ → Set E) : Prop := ∀ t, ∀ e ∈ S t, ∀ e' ∈ S t, ∀ x, dps_inc G e x → dps_inc G e' x → e = e'
