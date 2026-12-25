import AFTD.Prelude

/-!
# partition_crank

Topic: elementary_number_theory   Node: 888f9505e35b

Provenance: formalization of a published result. Source: arXiv:2612.39290, Section 1, lines 216-218

For an integer partition p of n of type Nat.Partition n, with omega = p.parts.count 1 being the number of parts equal to 1: if omega = 0, partition_crank p is the largest part (p.parts.fold max 0 : ℤ); otherwise, it is the number of parts strictly greater than omega minus omega, ((p.parts.filter (fun x => omega < x)).card : ℤ) - (omega : ℤ).
-/

/-- The crank of an integer partition. -/
def partition_crank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  let ω := p.parts.count 1
  if ω = 0 then
    (p.parts.fold max 0 : ℤ)
  else
    ((p.parts.filter (fun x => ω < x)).card : ℤ) - (ω : ℤ)
