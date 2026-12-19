import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors

/-!
# stern_diatomic_dyadic_reduction

Topic: elementary_number_theory   Node: 19b819a6ccce

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Structural equivalence for the full conjecture.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. The assertion that for all dyadic shifts h and positive n one has H(h,n)=0 exactly at n=3h+1 is equivalent to the conjunction of the shift-one assertion and nonvanishing at every order m≠3h for the sequence s(h+j)+s(h+j+1)+s(h+j+2) at every dyadic shift h.
-/

namespace DiatomicBlocks
open LUMoment

lemma odd_iff (h m : ℕ) : (hankel s (2*h) (2*m+1)).det = 0 ↔
    (hankel s h (m+1)).det = 0 ∨ (hankel t h m).det = 0 := by
  have e : (hankel s (2*h) (2*m+1)).det =
      (-1:ℚ)^m * (hankel s h (m+1)).det * (hankel t h m).det :=
    stern_diatomic_odd_order_factor h m
  rw [e,mul_eq_zero,mul_eq_zero]
  simp

lemma step_iff (h : ℕ)
    (hh : ∀ n : ℕ, 1 ≤ n → ((hankel s h n).det = 0 ↔ n = 3*h+1)) :
    (∀ n : ℕ, 1 ≤ n → ((hankel s (2*h) n).det = 0 ↔ n = 3*(2*h)+1)) ↔
      ∀ m : ℕ, m ≠ 3*h → (hankel t h m).det ≠ 0 := by
  constructor
  · intro hg m hm hz
    have := (hg (2*m+1) (by omega)).mp ((odd_iff h m).mpr (.inr hz))
    omega
  · intro ht
    have oddcase (m : ℕ) : (hankel s (2*h) (2*m+1)).det = 0 ↔ 2*m+1 = 3*(2*h)+1 := by
      rw [odd_iff,hh _ (by omega)]
      by_cases he : m = 3*h
      · exact iff_of_true (.inl (by omega)) (by omega)
      · rw [or_iff_left (ht m he)]
        omega
    intro n hn
    obtain ⟨m, hem|hom⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
    · subst n
      refine ⟨fun hz => ?_,fun h' => by omega⟩
      obtain ⟨ha,hb⟩ := stern_diatomic_even_neighbors h m hz
      rw [show 2*m-1 = 2*(m-1)+1 by omega] at ha
      have hlow := (oddcase (m-1)).mp ha
      have := (oddcase m).mp hb
      omega
    · subst n
      exact oddcase m

end DiatomicBlocks

theorem stern_diatomic_dyadic_reduction :
    (∀ a n : ℕ, 1 ≤ n →
      ((LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) n).det = 0 ↔
        n = 3 * 2^a + 1)) ↔
    (∀ n : ℕ, 1 ≤ n →
      ((LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 n).det = 0 ↔ n = 4)) ∧
    (∀ a m : ℕ, m ≠ 3 * 2^a →
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
          sternDiatomic (j+2)) (2^a) m).det ≠ 0) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    intro a
    apply (DiatomicBlocks.step_iff (2^a) (h a)).mp
    simpa only [pow_succ', Nat.mul_assoc] using h (a+1)
  · rintro ⟨hb, ht⟩ a
    induction a with
    | zero => simpa using hb
    | succ a ih =>
      rw [pow_succ']
      exact (DiatomicBlocks.step_iff (2^a) ih).mpr (ht a)
