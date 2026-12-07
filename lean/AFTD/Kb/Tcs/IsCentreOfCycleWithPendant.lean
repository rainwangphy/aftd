import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendant

/-!
# is_centre_of_cycle_with_pendant

Topic: graphs   Node: a5fec400a55d

Provenance: formalization of a published result. Source: arXiv:2612.03131, Section 1

A vertex v in a simple graph H is the centre of a copy of C_n^k if there exists an injective graph homomorphism from cycle_with_pendant n k to H that maps the centre vertex 0 of the cycle to v.
-/

/-- A vertex v in H is the centre of a copy of C_n^k if there is an injective homomorphism from C_n^k to H mapping the centre to v. -/
def is_centre_of_cycle_with_pendant {W : Type*} (H : SimpleGraph W) (n k : ℕ) [NeZero n] (v : W) : Prop := ∃ f : cycle_with_pendant n k →g H, Function.Injective f ∧ f (Sum.inr 0) = v
