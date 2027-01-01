import AFTD.Prelude

/-!
# DpsMultigraph

Topic: algorithms   Node: be24a86fe25f

Provenance: formalization of a published result. Source: arXiv:2612.50921 Appendix D.2 (scout/2612-50921-better-perpetual-scheduling-5-4-approximate-bamboo-garden-t.md:3982)

A loopless multigraph on vertex type V and edge type E, given by endpoint maps fst : E → V and snd : E → V such that fst e ≠ snd e for all e.
-/

/-- A loopless multigraph with vertex type V and edge type E, specified by endpoint maps fst and snd. -/
structure DpsMultigraph (V E : Type*) where
  fst : E → V
  snd : E → V
  ne : ∀ e, fst e ≠ snd e
