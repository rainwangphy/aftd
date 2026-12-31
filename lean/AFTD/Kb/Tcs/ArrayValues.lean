import AFTD.Prelude

/-!
# array_values

Topic: online_algorithms   Node: 4ebcaf21d5a1

Provenance: original. Related work: arXiv:2610.15438

Given natural numbers n and m, a real sequence y : Fin n → ℝ, and a placement p : Fin n → Fin m, array_values y p is the function Fin m → Option ℝ mapping each cell c to some (y i) for an index i with p i = c if such an i exists, and none otherwise.
-/

/-- The value stored in cell c of an array of size m when arrived items y are placed according to p, or none if the cell is empty. -/
noncomputable def array_values {n m : ℕ} (y : Fin n → ℝ) (p : Fin n → Fin m) : Fin m → Option ℝ := fun c => if h : ∃ i : Fin n, p i = c then some (y h.choose) else none
