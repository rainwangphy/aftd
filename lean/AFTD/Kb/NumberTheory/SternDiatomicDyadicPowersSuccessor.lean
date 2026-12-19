import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicEdgeEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneSecondLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_dyadic_powers_successor

Topic: elementary_number_theory   Node: bca5601a14e9

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Nonvanishing one above the powers of two via a second lift.

For every pair of natural numbers b,a, let h=2^b and n=4·2^(b+a)+1. The determinant over the rationals of the n by n matrix with entries s(i+j+h), indexed from zero, is nonzero. Here s is the diatomic sequence.
-/

theorem stern_diatomic_dyadic_powers_successor (b a : ℕ) :
    (show Matrix (Fin (4*2^(b+a)+1)) (Fin (4*2^(b+a)+1)) ℚ from
      fun i j => (sternDiatomic (i.val + j.val + 2^b) : ℚ)).det ≠ 0 := by
  change (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^b) (4*2^(b+a)+1)).det ≠ 0
  rw [pow_add,ne_eq,stern_diatomic_dyadic_edge_equivalence b (2^a) (Nat.one_le_pow _ _ (by decide))]
  obtain ⟨t,he|ho⟩ : ∃ t, a=2*t ∨ a=2*t+1 := ⟨a/2,by omega⟩
  · subst a
    exact stern_diatomic_shift_one_second_lift _
  · subst a
    exact stern_diatomic_dyadic_lifted_edges 0 t _ (.inr (by simp))
