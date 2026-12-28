import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_insertion_witness

Topic: combinatorics   Node: 985c80678c1a

Provenance: helper lemma. OP-4489, extension of the sufficient insertion condition in arXiv:2612.40327, Section 3, to homogeneous sequences.

A homogeneous ambient sequence of length at least d+1 has an ordered subsequence of length n separated by r open affine halfspaces with empty intersection, using the subsequence residues. Some ambient point lies in all but one of those halfspaces.
-/

/-- A homogeneous ambient sequence of length at least d+1 has an ordered subsequence of length n separated by r open affine halfspaces with empty intersection, using the subsequence residues. Some ambient point lies in all but one of those halfspaces. -/
def alternating_tverberg_insertion_witness (d r n : ℕ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Fin d → ℝ) (f : Fin n ↪o Fin m)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ) (site : Fin m) (excluded : Fin r),
    d+1 ≤ m ∧ is_order_type_homogeneous d m p ∧
    (∀ x : Fin d → ℝ, ∃ i, L i x ≤ b i) ∧
    (∀ (k : Fin n) (i : Fin r), k.val % r = i.val → b i < L i (p (f k))) ∧
    ∀ i, i ≠ excluded → b i < L i (p site)
