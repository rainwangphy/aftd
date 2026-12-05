import AFTD.Prelude

/-!
# ManyToManyMatching

Topic: matching_markets   Node: ce131ada2b97

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

A many-to-many matching between types F and W with decidable equality consists of a function firm : F → Finset W assigning to each firm a finite set of workers, and a function worker : W → Finset F assigning to each worker a finite set of firms, such that for all f : F and w : W, w ∈ firm f if and only if f ∈ worker w.
-/

/-- A many-to-many matching between firms F and workers W. -/
structure ManyToManyMatching (F W : Type*) [DecidableEq F] [DecidableEq W] where
  firm : F → Finset W
  worker : W → Finset F
  mem_firm_iff_mem_worker : ∀ (f : F) (w : W), w ∈ firm f ↔ f ∈ worker w
