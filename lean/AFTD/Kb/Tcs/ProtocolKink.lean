import AFTD.Prelude
import AFTD.Kb.Tcs.MinLeafCount

/-!
# protocol_kink

Topic: communication   Node: a7645804376a

Provenance: formalization of a published result. Source: arXiv:2612.49535, Section Definition

The kink of a two-party function f is the number of leaves saved by solving two copies together rather than separately: L(f)^2 - L(f^(x 2)).
-/

/-- The kink of a communication problem f, defined as L(f)^2 - L(f^(x 2)). -/
noncomputable def protocol_kink {X Y α : Type*} (f : X → Y → α) : ENat := (min_leaf_count f) ^ 2 - min_leaf_count (fun (x : X × X) (y : Y × Y) => (f x.1 y.1, f x.2 y.2))
