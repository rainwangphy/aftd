import AFTD.Prelude

/-!
# grid_middle_layer_size

Topic: combinatorics   Node: 930a8062cedf

Provenance: formalization of a published result. Source: arXiv:2612.40703, Section 1.3

The middle layer size ℓ(t,n) is the number of elements of rank ⌊(t-1)n/2⌋ in [t]^n.
-/

/-- The size ℓ(t, n) of the middle layer in the discrete grid [t]^n. -/
def grid_middle_layer_size (n t : ℕ) : ℕ := ((Finset.univ : Finset (Fin n → Fin t)).filter (fun x => (∑ i : Fin n, (x i : ℕ)) = (t - 1) * n / 2)).card
