import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTerminalSubstitutionPositiveCoefficientSeparation
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# unequal_terminal_fork_activity_inversion

Topic: graphs   Node: 26d978858e2d

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

Two local fork columns with distinct intercepts and the same nonzero slope separate the positive coefficients of the two macro responses after a quadratic activity substitution.
-/

open Polynomial Finset
namespace ForkActivity
variable {K : Type*} [Field K]
noncomputable def port (c m : K) : K[X] := C c + C m*X

private theorem low (c m : K) : (port c m).natDegree<2 := by
  apply lt_of_le_of_lt (natDegree_add_le ..)
  apply max_lt
  · simp
  · apply lt_of_le_of_lt (natDegree_C_mul_le ..); simp

theorem indep (p q m : K) (diff : p≠q) (nz : m≠0) (c : Fin 2 → K)
    (eq : (∑ i : Fin 2,port (![p,q] i) m*C (c i))=0) : ∀ i,c i=0 := by
  rw [Fin.sum_univ_two] at eq
  change port p m*C (c 0)+port q m*C (c 1)=0 at eq
  have z:=congrArg (fun P : K[X] => P.eval 0) eq
  have o:=congrArg (fun P : K[X] => P.eval 1) eq
  simp [port] at z o
  have add_:m*(c 0+c 1)=0 := by linear_combination o-z
  have can := (mul_eq_zero.mp add_).resolve_left nz
  have d : (p-q)*c 0=0 := by linear_combination z-q*can
  have zz := (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr diff)
  have oo : c 1=0 := by simpa [zz] using can
  intro i; fin_cases i
  · exact zz
  · exact oo
end ForkActivity

open Polynomial Finset ForkActivity in
theorem unequal_terminal_fork_activity_inversion
    {K : Type*} [Field K] (M E : K[X]) (p q r : K) (Q : Fin 2 → K[X])
    (degree : M.natDegree=2) (small : E.natDegree<2) (dist : p≠q) (slope : r≠0)
    (obs : E+(∑ i : Fin 2,port (![p,q] i) r*(Q i).comp M)=0) :
    ∀ i n,0<n → (Q i).coeff n=0 := by
  apply uniform_terminal_substitution_positive_coefficient_separation M E
    (fun i : Fin 2 => port (![p,q] i) r) Q (by omega) (by omega)
    (fun i => degree ▸ low _ _) (indep p q r dist slope) obs
