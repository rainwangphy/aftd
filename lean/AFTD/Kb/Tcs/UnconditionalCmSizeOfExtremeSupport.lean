import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.UnconditionalCmRankBound

/-!
# unconditional_cm_size_of_extreme_support

Topic: combinatorics   Node: 3785ff0accd7

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Top cycles in the ambient lattice.

For every d≥1, a finite unconditional lattice with ambient interval homology vanishing below top degree has at least 3^d+1 elements if each element moved by all coordinate involutions is an atom or a coatom.
-/

open Finset
open scoped Classical

theorem unconditional_cm_size_of_extreme_support {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] [GradeOrder ℕ L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (hd : 1 ≤ d)
    {K : Type*} [Field K] {o : L ↪ ℕ} (cm : interval_order_cohen_macaulay K o)
    (extreme : ∀ x : L, lattice_involution_support s x = univ → IsAtom x ∨ IsCoatom x) :
    3 ^ d + 1 ≤ Fintype.card L := by
  obtain ⟨r,rb,rt,inc⟩ := h.2.2.2 univ
  rw [card_univ,Fintype.card_fin] at rt
  have mono : StrictMono r := fun {a b} ab => (inc a b (subset_univ _) (subset_univ _) ab).1
  obtain ⟨x,full,bx,xt,bd⟩ := unconditional_cm_rank_bound h hd cm r rb rt mono
  have pos := mono bx
  have lt := mono xt
  have level : r x = 1 ∨ r x = d := by
    rcases extreme x full with at'|co
    · left
      by_contra ne
      obtain ⟨v,_,bv,vx⟩ := (inc _ _ (subset_univ _) (subset_univ _) bx).2 (by omega)
      exact bv.ne' (at'.2 v vx)
    · right
      by_contra ne
      obtain ⟨v,_,xv,vt⟩ := (inc _ _ (subset_univ _) (subset_univ _) xt).2 (by omega)
      exact vt.ne (co.2 v xv)
  have mx : max (r x) (d+1-r x) = d := by omega
  rw [mx] at bd
  have le : (5^d * 3^d) * 3^d ≤ 5^d * 3^d * (Fintype.card L - 1) := by
    rw [mul_assoc,← mul_pow,mul_comm (5^d),show (3:ℕ)*3 = 9 by decide]
    exact bd
  have lo := Nat.le_of_mul_le_mul_left le (by positivity)
  have pos : 0 < 3^d := by positivity
  omega
