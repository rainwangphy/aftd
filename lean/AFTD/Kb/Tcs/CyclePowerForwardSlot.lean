import AFTD.Prelude

/-!
# cycle_power_forward_slot

Topic: combinatorics   Node: fd39cbf62814

Provenance: formalization of a published result. Source: arXiv:2611.34620, Section 3

For integers n and r and a vertex x in ZMod n, the forward slot of x is the set of r+1 consecutive vertices {x, x+1, ..., x+r}.
-/

/-- Forward slot of length r+1 starting at x in ZMod n. -/
def cycle_power_forward_slot (n r : ℕ) (x : ZMod n) : Finset (ZMod n) := (Finset.range (r + 1)).image (fun (j : ℕ) => x + (j : ZMod n))
