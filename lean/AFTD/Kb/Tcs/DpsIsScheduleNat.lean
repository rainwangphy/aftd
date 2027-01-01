import AFTD.Prelude
import AFTD.Kb.Tcs.DpsMultigraph
import AFTD.Kb.Tcs.DpsInc

/-!
# dps_is_schedule_nat

Topic: algorithms   Node: 8e18cb182f97

Provenance: formalization of a published result. Source: arXiv:2612.50921 Definition 1.1 (scout/2612-50921-better-perpetual-scheduling-5-4-approximate-bamboo-garden-t.md:451)

A schedule S : ℕ → Set E is a matching schedule if for every day t ∈ ℕ, no two distinct edges in S(t) share an endpoint.
-/

/-- A schedule S : ℕ → Set E on non-negative days chooses a matching on each day. -/
def dps_is_schedule_nat {V E : Type*} (G : DpsMultigraph V E) (S : ℕ → Set E) : Prop := ∀ t, ∀ e ∈ S t, ∀ e' ∈ S t, ∀ x, dps_inc G e x → dps_inc G e' x → e = e'
