import AFTD.Prelude
import AFTD.Kb.Tcs.LuSignedTraceGirth

/-!
# lu_trace_product_prime_powers

Topic: graphs   Node: e01bccdadaa5

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For two by two matrices A,B over a commutative ring of prime characteristic p, suppose twice the trace of AB equals the product of the traces. Then twice the trace of A^(p^r) B^(p^s) equals tr(A)^(p^r) tr(B)^(p^s) for any natural numbers r and s.
-/

namespace LUWalk
theorem frob_trace {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Matrix (Fin 2) (Fin 2) R) (r : ℕ) :
    (A ^ p ^ r).trace = A.trace ^ p ^ r := by
  have adj (B : Matrix (Fin 2) (Fin 2) R) : B + B.adjugate = B.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace, Matrix.adjugate_fin_two, Fin.sum_univ_two]
    ring
  have hc : Commute A A.adjugate := by
    show A * A.adjugate = A.adjugate * A
    rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
  have he := add_pow_char_pow_of_commute p r hc
  rw [adj, ← Matrix.adjugate_pow, adj, _root_.smul_pow, one_pow] at he
  simpa using (congrArg (fun B : Matrix (Fin 2) (Fin 2) R => B 0 0) he).symm

end LUWalk

namespace LUWalk

theorem half_trace_left {R : Type} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (h : 2 * (A * B).trace = A.trace * B.trace) (n : ℕ) :
    2 * (A^n * B).trace = (A^n).trace * B.trace := by
  have hh : ∃ x y : R, A^n = x • A + y • (1 : Matrix (Fin 2) (Fin 2) R) := by
    induction n with
    | zero => exact ⟨0,1,by simp⟩
    | succ n ih =>
      obtain ⟨x,y,e⟩ := ih
      refine ⟨x * A.trace + y, -(x * A.det),?_⟩
      rw [pow_succ,e,add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,cayley,smul_sub,
        smul_smul,smul_smul,neg_smul,add_smul]
      abel
  obtain ⟨x,y,e⟩ := hh
  rw [e,add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul,Matrix.trace_fin_two (1 : Matrix (Fin 2) (Fin 2) R),Matrix.one_apply_eq]
  linear_combination x*h

theorem half_trace_both {R : Type} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (h : 2 * (A * B).trace = A.trace * B.trace) (m n : ℕ) :
    2 * (A^m * B^n).trace = (A^m).trace * (B^n).trace := by
  rw [Matrix.trace_mul_comm,mul_comm (A^m).trace]
  apply half_trace_left
  rw [Matrix.trace_mul_comm,mul_comm B.trace]
  exact half_trace_left A B h m

end LUWalk

theorem lu_trace_product_prime_powers {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A B : Matrix (Fin 2) (Fin 2) R) (h : 2 * (A * B).trace = A.trace * B.trace) (r s : ℕ) :
    2 * (A^(p^r) * B^(p^s)).trace = A.trace ^ (p^r) * B.trace ^ (p^s) := by
  rw [LUWalk.half_trace_both _ _ h, LUWalk.frob_trace p, LUWalk.frob_trace p]
