import AFTD.Prelude
import AFTD.Kb.Tcs.IsMinimalPiCover

/-!
# phi_family

Topic: combinatorics   Node: bd4c82cbd123

Provenance: formalization of a published result. Source: scout/2612-27071-maximum-number-of-minimal-covers-of-a-family.md:111

For a finite family F of finite sets and natural numbers p and i, phi_family F p i is the number of subsets C of ⋃ F of cardinality p + i such that |C ∩ e| ≥ p for all e ∈ F and no proper subset of C meets every edge in at least p vertices (i.e. C is a minimal (p, i)-cover of F).
-/

/-- The number of minimal (p, i)-covers of a finite set family F. -/
noncomputable def phi_family {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (p i : ℕ) : ℕ := open scoped Classical in ((F.biUnion id).powerset.filter (fun C => is_minimal_pi_cover F p i C)).card
