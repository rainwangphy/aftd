import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair

/-!
# stern_diatomic_dyadic_break

Topic: elementary_number_theory   Node: 219a811be8bf

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

For h=2^a the residual s(i+4h)+s(i+3h)−2s(i+h)−s(i+2h) of the four-term relation is −4 at i=3h+1.
-/

theorem stern_diatomic_dyadic_break (a : ℕ) :
    let h := 2^a
    sternDiatomic (3*h+1+4*h) + sternDiatomic (3*h+1+3*h) + 4 =
      2 * sternDiatomic (3*h+1+h) + sternDiatomic (3*h+1+2*h) := by
  induction a with
  | zero =>
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
    norm_num [e0,e1,e2,e3,e4,e5,e6,e7,e8]
  | succ a ih =>
    dsimp only at ih ⊢
    rw [pow_succ]
    have e (u : ℕ) : sternDiatomic (3*(2^a*2)+1+u*2) =
        sternDiatomic (3*2^a+u) + sternDiatomic (3*2^a+1+u) := by
      rw [show 3*(2^a*2)+1+u*2=2*(3*2^a+u)+1 by omega, (stern_diatomic_double_pair _).2,
        show 3*2^a+u+1=3*2^a+1+u by omega]
    rw [← mul_assoc 4, ← mul_assoc 3 (2^a) 2,← mul_assoc 2 (2^a) 2]
    simp only [show 3*2^a*2=3*(2^a*2) by omega] at *
    have hx := stern_diatomic_dyadic_relation a (3*2^a) le_rfl
    have hb := e (3*2^a)
    rw [show 3*2^a*2=3*(2^a*2) by omega] at hb
    rw [e,hb,e,e]
    omega
