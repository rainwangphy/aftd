import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor

/-!
# stern_diatomic_half_grid_equivalence

Topic: elementary_number_theory   Node: 0777e7c54bac

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper handles the unshifted case and checks bounded shifts. Reduces every order congruent to one modulo half the dyadic shift, at shifts at least eight, to shift eight by proving filtered nonvanishing even in the middle of the binary singular interval.

Use the fixed diatomic sequence s from the knowledge base, with s(0)=0, s(1)=1, s(2j)=s(j), s(2j+1)=s(j)+s(j+1). Write H(f,h,n) for LUMoment.hankel f h n, the square matrix of size n with entry f(h+i+j) at zero-based row i and column j. For all natural a,m, with s viewed in the rationals, det H(s,2^(a+3),2^(a+2)·m+1) is zero if and only if det H(s,8,4m+1) is zero.
-/

theorem stern_diatomic_half_grid_equivalence (a m : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+3)) (2^(a+2)*m+1)).det=0 ↔
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 8 (4*m+1)).det=0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ' _ (a+3),pow_succ' _ (a+2),mul_assoc,
      DiatomicBlocks.odd_iff,←pow_succ' _ (a+2)]
    exact (or_iff_left (stern_diatomic_filtered_half_grid a m)).trans ih
