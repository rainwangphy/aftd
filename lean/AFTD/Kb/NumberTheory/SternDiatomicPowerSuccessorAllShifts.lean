import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicPowersSuccessor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredPowers
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation

/-!
# stern_diatomic_power_successor_all_shifts

Topic: elementary_number_theory   Node: 96c9d88c4b00

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Extends stern_diatomic_dyadic_powers_successor from orders 4·2^(a+j)+1 at shift 2^a to every power of two plus one at every dyadic shift.

For all natural numbers a and k, the rational Hankel determinant of order 2^k+1 of the diatomic sequence at shift 2^a is nonzero. Its entries are s(i+j+2^a) for i and j from 0 through 2^k.
-/

theorem stern_diatomic_power_successor_all_shifts (a k : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (2^k+1)).det ≠ 0 := by
  induction k generalizing a with
  | zero => exact DiatomicCycle.orderTwo a
  | succ k ih =>
    cases a with
    | succ a =>
      rw [pow_succ' _ a,pow_succ' _ k]
      intro he
      exact ((DiatomicBlocks.odd_iff (2^a) (2^k)).mp he).elim (ih a)
        (stern_diatomic_filtered_powers a k)
    | zero =>
      cases k with
      | zero =>
        obtain ⟨_,e1,e2,e3,e4,e5,_⟩:=DiatomicBlocks.small
        change (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 3).det ≠ 0
        norm_num [Matrix.det_fin_three,LUMoment.hankel,e1,e2,e3,e4,e5]
      | succ k =>
        rw [show (2:ℕ)^k.succ.succ=4*2^(0+k) by rw [pow_succ,pow_succ,Nat.zero_add]; ring]
        exact stern_diatomic_dyadic_powers_successor 0 k
