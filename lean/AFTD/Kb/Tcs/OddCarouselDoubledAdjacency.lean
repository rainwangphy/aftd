import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.Tcs.CarouselPhi

/-!
# odd_carousel_doubled_adjacency

Topic: combinatorics   Node: aaf682b758cb

Provenance: helper lemma. OP-3410, arXiv:2612.14000, Question 9.2(a). Helper for exists_tournament_carousel_copy_count_eq, adapting the construction in the OP-3412 technique note.

For k natural and a,b modulo 2k+1 let i,j be the least nonnegative residues of 2a and 2b. The odd carousel has the arc a to b exactly if i<j and i,j have equal parity, or j<i and they have different parity.
-/

theorem odd_carousel_doubled_adjacency {k : ℕ} (a b : ZMod (2*k+1)) :
    let i := (carousel_phi (2*k+1) a).val
    let j := (carousel_phi (2*k+1) b).val
    (carousel_tournament k).Adj a b ↔
      (i < j ∧ i % 2 = j % 2) ∨ (j < i ∧ i % 2 ≠ j % 2) := by
  simp only [carousel_tournament, Finset.mem_Icc, carousel_phi, two_mul]
  have wrap (x y : ZMod (2*k+1)) :
      (x+y).val = x.val + y.val ∨ x.val + y.val = (x+y).val + (2*k+1) :=
    (lt_or_ge (x.val+y.val) (2*k+1)).imp ZMod.val_add_of_lt ZMod.val_add_val_of_le
  have h := wrap (a+a) ((b-a)+(b-a))
  rw [show a+a+((b-a)+(b-a)) = b+b by abel] at h
  have d := wrap (b-a) (b-a)
  have := ZMod.val_lt (b-a)
  have := ZMod.val_lt (a+a)
  have := ZMod.val_lt (b+b)
  omega
