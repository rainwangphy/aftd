import AFTD.Prelude
import AFTD.Kb.Tcs.StBinaryDetSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# st_binary_choice

Topic: graphs   Node: d864f64be613

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md.

For a linearly ordered family of contacts, each with two alternative positions in opposite orientations, take the inversion matrix of the chosen positions with diagonal equal to the orientation flags. The sum in the binary field of its determinants is the determinant of the matrix with diagonal one and off-diagonal the parity of the four possible inversions of that pair. In particular, a nonzero latter determinant implies a choice of nonsingular inversion matrix.
-/

namespace STBinary

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def invEntry (p : ι → Bool → ℕ) (i j : ι) (a b : Bool) : ZMod 2 :=
  if i = j then (if a && b then 1 else 0)
  else if (i < j ∧ p j b < p i a) ∨ (j < i ∧ p i a < p j b) then 1 else 0

def invMatrix (p : ι → Bool → ℕ) (x : ι → Bool) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j => invEntry p i j (x i) (x j)

def interlace (p : ι → Bool → ℕ) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then 1 else ∑ a, ∑ b, invEntry p i j a b

end STBinary

open STBinary

theorem st_binary_choice {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι → Bool → ℕ) :
    (∑ x : ι → Bool, (invMatrix p x).det) = (interlace p).det ∧
    ((interlace p).det ≠ 0 → ∃ x : ι → Bool, (invMatrix p x).det ≠ 0) := by
  have sym (i j : ι) (a b : Bool) : invEntry p i j a b = invEntry p j i b a := by
    unfold invEntry
    simp only [eq_comm (a := j) (b := i), Bool.and_comm b a, or_comm]
  have total : (∑ x : ι → Bool, (invMatrix p x).det) = (interlace p).det := by
    unfold invMatrix interlace
    rw [st_binary_det_sum _ sym]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    split
    · simp [invEntry]
    · rfl
  refine ⟨total, fun h => ?_⟩
  by_contra! bad
  exact h (total.symm.trans (Finset.sum_eq_zero fun i _ => bad i))
