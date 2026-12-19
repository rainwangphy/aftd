import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair

/-!
# stern_diatomic_dyadic_relation

Topic: elementary_number_theory   Node: 3ec353630d8b

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjecture 5.2 (OP-3911). Auxiliary lemma for the dyadic shifts.

At every dyadic step h = 2^a and every natural i from zero to 3h inclusive, the two values of the diatomic sequence at i+4h and i+3h sum to twice the value at i+h plus the value at i+2h.
-/

lemma DiatomicBlocks.small :
    sternDiatomic 0 = 0 ∧ sternDiatomic 1 = 1 ∧ sternDiatomic 2 = 1 ∧
    sternDiatomic 3 = 2 ∧ sternDiatomic 4 = 1 ∧ sternDiatomic 5 = 3 ∧
    sternDiatomic 6 = 2 ∧ sternDiatomic 7 = 3 ∧ sternDiatomic 8 = 1 := by
  have z : sternDiatomic 0 = 0 := by rw [sternDiatomic]
  have o : sternDiatomic 1 = 1 := by rw [sternDiatomic]
  have h1 := stern_diatomic_double_pair 1
  have h2 := stern_diatomic_double_pair 2
  have h3 := stern_diatomic_double_pair 3
  have h4 := stern_diatomic_double_pair 4
  norm_num at h1 h2 h3 h4
  omega

theorem stern_diatomic_dyadic_relation (a i : ℕ) (hi : i ≤ 3 * 2^a) :
    sternDiatomic (i + 4 * 2^a) + sternDiatomic (i + 3 * 2^a) =
      2 * sternDiatomic (i + 2^a) + sternDiatomic (i + 2 * 2^a) := by
  induction a generalizing i with
  | zero =>
    norm_num at hi
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
    interval_cases i <;> norm_num [e0,e1,e2,e3,e4,e5,e6,e7,e8]
  | succ a ih =>
    rw [pow_succ] at hi ⊢
    obtain ⟨k,hk|hk⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2,by omega⟩
    · have e (u : ℕ) : sternDiatomic (i+u*2) = sternDiatomic (k+u) := by
        rw [show i+u*2=2*(k+u) by omega, (stern_diatomic_double_pair _).1]
      rw [← mul_assoc 4,← mul_assoc 3,← mul_assoc 2 (2^a) 2,e,e,e,e]
      exact ih k (by omega)
    · have e (u : ℕ) : sternDiatomic (i+u*2) =
          sternDiatomic (k+u) + sternDiatomic (k+1+u) := by
        rw [show i+u*2=2*(k+u)+1 by omega, (stern_diatomic_double_pair _).2,
          show k+u+1=k+1+u by omega]
      rw [← mul_assoc 4,← mul_assoc 3,← mul_assoc 2 (2^a) 2,e,e,e,e]
      have h₁ := ih k (by omega)
      have h₂ := ih (k+1) (by omega)
      omega
