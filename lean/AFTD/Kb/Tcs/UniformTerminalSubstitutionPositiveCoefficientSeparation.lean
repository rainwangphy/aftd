import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# uniform_terminal_substitution_positive_coefficient_separation

Topic: graphs   Node: 5b0249163418

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

A grouped product of independent local marked columns of degree less than a macro activity degree recovers every positive macro coefficient, despite an arbitrary error below that degree.
-/

open Polynomial Finset
namespace TerminalSubstitution
variable {K : Type*} [Field K]

theorem digit_injective (M : K[X]) (pos : 0<M.natDegree) (F : (K[X])[X])
    (bound : ∀ n,(F.coeff n).natDegree<M.natDegree) (zero_ : F.eval M=0) : F=0 := by
  have non : M≠0 := by intro h; simp [h] at pos
  have peel (P : (K[X])[X]) (h : (P.coeff 0).natDegree<M.natDegree) (z : P.eval M=0) :
      P.coeff 0=0 ∧ P.divX.eval M=0 := by
    have eq := congrArg (eval M) (X_mul_divX_add P)
    simp only [eval_add,eval_mul,eval_X,eval_C,z] at eq
    have div : M ∣ P.coeff 0 := by use -(P.divX.eval M); linear_combination eq
    have pc : P.coeff 0=0 := by
      by_contra ne; exact (not_lt_of_ge (natDegree_le_of_dvd div ne)) h
    rw [pc,add_zero] at eq
    exact ⟨pc,(mul_eq_zero.mp eq).resolve_left non⟩
  have coeffs (n : ℕ) (P : (K[X])[X]) (h : ∀ k,(P.coeff k).natDegree<M.natDegree)
      (z : P.eval M=0) : P.coeff n=0 := by
    induction n generalizing P with
    | zero => exact (peel P (h 0) z).1
    | succ n ih =>
      have h' (k : ℕ) : (P.divX.coeff k).natDegree<M.natDegree := by simpa using h (k+1)
      simpa using ih P.divX h' (peel P (h 0) z).2
  exact Polynomial.ext fun n => by simpa using coeffs n F bound zero_

end TerminalSubstitution

open Polynomial Finset TerminalSubstitution in
theorem uniform_terminal_substitution_positive_coefficient_separation
    {K I : Type*} [Field K] [Fintype I]
    (M E : K[X]) (A Q : I → K[X]) (pos : 0<M.natDegree)
    (err : E.natDegree<M.natDegree) (low : ∀ i,(A i).natDegree<M.natDegree)
    (indep : ∀ c : I → K,(∑ i,A i * C (c i))=0 → ∀ i,c i=0)
    (obs : E+∑ i,A i*(Q i).comp M=0) : ∀ i n,0<n → (Q i).coeff n=0 := by
  classical
  let T (i : I) : (K[X])[X] := C (A i)*(Q i).map (C : K →+* K[X])
  let F : (K[X])[X] := C E+∑ i,T i
  have cf (i : I) (n : ℕ) : (T i).coeff n=A i*C ((Q i).coeff n) := by simp [T]
  have limit (i : I) (n : ℕ) : ((T i).coeff n).natDegree<M.natDegree := by
    rw [cf]; exact lt_of_le_of_lt (natDegree_mul_C_le ..) (low i)
  have hb (n : ℕ) : (F.coeff n).natDegree<M.natDegree := by
    simp only [F,coeff_add,finsetSum_coeff]
    apply lt_of_le_of_lt (natDegree_add_le ..)
    apply max_lt
    · by_cases h:n=0
      · simpa [h] using err
      · simpa [coeff_C,h] using pos
    · apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i _ => Nat.le_sub_one_of_lt (limit i n)))
      omega
  have val (i : I) : (T i).eval M=A i*(Q i).comp M := by
    simp [T,eval_map,comp]
  have z : F.eval M=0 := by simpa only [F,eval_add,eval_C,eval_finsetSum,val] using obs
  have fz:=digit_injective M pos F hb z
  intro i n hn
  have co:=congrArg (fun P : (K[X])[X] => P.coeff n) fz
  simp only [F,coeff_add,coeff_C,if_neg (Nat.ne_of_gt hn),zero_add,finsetSum_coeff,cf,coeff_zero] at co
  exact indep (fun j => (Q j).coeff n) co i
