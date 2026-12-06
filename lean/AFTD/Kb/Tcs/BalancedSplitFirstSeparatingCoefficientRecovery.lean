import AFTD.Prelude
import AFTD.Kb.Tcs.CoprimeSplitMarkedResponseRecovery

/-!
# balanced_split_first_separating_coefficient_recovery

Topic: graphs   Node: c66ab6f9f4e2

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

For two balanced side codes agreeing through a power of the shifted edge variable, a coprime first difference forces both degree-bounded marked responses in the crossing identity to vanish.
-/

open Polynomial
namespace SplitContact

private theorem initial_product (A B : (ℚ[X])[X]) (n : ℕ)
    (h : ∀ j < n, B.coeff j=0) : (A*B).coeff n=A.coeff 0*B.coeff n := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (0,n)
  · intro ij hij ne
    have he : ij.1 + ij.2=n := by simpa using hij
    have lt : ij.2<n := by
      by_contra hn
      apply ne
      exact Prod.ext (by simp only [Prod.fst]; omega) (by simp only [Prod.snd]; omega)
    simp [h _ lt]
  · simp

theorem cancel_contact (P Q R A B : (ℚ[X])[X]) (m : ℕ)
    (reg : P.coeff 0 ≠ 0) (difference : Q=P+X^m*R) (obs : Q*A+P*B=0) :
    ∃ C : (ℚ[X])[X], A+B=X^m*C ∧ R*A+P*C=0 := by
  have eq : P*(A+B)=X^m*(-(R*A)) := by rw [difference] at obs; linear_combination obs
  obtain ⟨C,hC⟩ := (prime_X (R:=ℚ[X])).pow_dvd_of_dvd_mul_left m
    (fun h => reg (X_dvd_iff.mp h)) ⟨_,eq⟩
  refine ⟨C,hC,?_⟩
  rw [hC] at eq
  have e : X^m*(R*A+P*C)=0 := by linear_combination eq
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)

theorem residual (P R A C : (ℚ[X])[X]) (n : ℕ)
    (reg : P.coeff 0 ≠ 0) (eq : R*A+P*C=0)
    (prior : ∀ j<n,A.coeff j=0) : P.coeff 0 ∣ R.coeff 0*A.coeff n := by
  have v (j : ℕ) (hj:j<n) : C.coeff j=0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have row := congrArg (fun f : (ℚ[X])[X] => f.coeff j) eq
      simp only [coeff_add,coeff_zero] at row
      rw [initial_product R A j (fun i hi => prior i (by omega)),prior j hj,mul_zero,zero_add,
          initial_product P C j (fun i hi => ih i hi (by omega))] at row
      exact (mul_eq_zero.mp row).resolve_left reg
  have row := congrArg (fun f : (ℚ[X])[X] => f.coeff n) eq
  simp only [coeff_add,coeff_zero] at row
  rw [initial_product R A n prior,initial_product P C n v] at row
  use -C.coeff n
  linear_combination row

end SplitContact

open Polynomial SplitContact in
theorem balanced_split_first_separating_coefficient_recovery
    (P Q R A B : (ℚ[X])[X]) (m : ℕ) (reg : P.coeff 0 ≠ 0)
    (difference : Q=P+X^m*R) (transverse : IsCoprime (P.coeff 0) (R.coeff 0))
    (bound : ∀ n, A.coeff n ≠ 0 → (A.coeff n).natDegree < (P.coeff 0).natDegree)
    (observed : Q*A+P*B=0) : A=0 ∧ B=0 := by
  obtain ⟨C,_,eq⟩ := cancel_contact P Q R A B m reg difference observed
  have ha (n : ℕ) : A.coeff n=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra non
      have div := transverse.dvd_of_dvd_mul_left (residual P R A C n reg eq ih)
      exact (not_lt_of_ge (natDegree_le_of_dvd div non)) (bound n non)
  have az : A=0 := Polynomial.ext fun n => by simpa using ha n
  have pz : P≠0 := by intro e; apply reg; simp [e]
  rw [az,mul_zero,zero_add] at observed
  exact ⟨az,(mul_eq_zero.mp observed).resolve_left pz⟩
