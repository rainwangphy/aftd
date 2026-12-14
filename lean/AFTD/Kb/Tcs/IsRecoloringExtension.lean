import AFTD.Prelude
import AFTD.Kb.Tcs.ProjectExcept

/-!
# is_recoloring_extension

Topic: graphs   Node: 5840e1f18b7c

Provenance: formalization of a published result. Source: arXiv:2612.08268 Section 1

A recoloring sequence σ on G extends a recoloring sequence σ' on G - v with base coloring α if mapping over σ the operation replacing vertex v's color with α v and destuttering consecutive identical colorings with respect to inequality yields σ'.
-/

/-- A recoloring sequence σ extends σ' on G - v if projecting out vertex v and destuttering yields σ'. -/
def is_recoloring_extension {V C : Type*} [DecidableEq V]
    (v : V) (α : V → C) (σ' σ : List (V → C)) : Prop := haveI : ∀ p : Prop, Decidable p := fun _ => Classical.propDecidable _
  (σ.map (project_except v (α v))).destutter (· ≠ ·) = σ'
