import AFTD.Prelude
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M

/-!
# lu_dyadic_lift

Topic: graphs   Node: 9350bf4cb9a6

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let u be a list of nonzero field elements with the pure trace condition LUJac.Valid. A closed chain that replaces consecutive pairs r(1−a), a(1−b) by −r, a, 1−a, b−1 and passes b to the next pair as its r gives another list v with pure trace and all weights nonzero.
-/

namespace LUJac
open Polynomial
variable {F : Type} [Field F]

inductive Chain : F → F → List F → List F → Prop
  | nil (r : F) : Chain r r [] []
  | step {r a b s t e : F} {u v : List F} (h1 : a+s = 1) (h2 : b+t = 1)
    (prev : Chain b e u v) :
    Chain r e (r*s :: a*t :: u) (-r :: a :: s :: -t :: v)

noncomputable def H (x : F[X]) (r : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![x,-C r*x;0,x^2-1]

theorem trans (x : F[X]) (r a b s t : F) (h1 : a+s = 1) (h2 : b+t = 1) :
    M x (-t) * M x s * M x a * M x (-r) * H x r =
    H x b * M (x^2) (a*t) * M (x^2) (r*s) := by
  rw [show s = 1-a by linear_combination h1, show t = 1-b by linear_combination h2]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [H,M] <;> ring

theorem chain_id {r b : F} {u v : List F} (h : Chain r b u v) (x : F[X]) :
    P x v * H x r = H x b * P (x^2) u := by
  induction h with
  | nil => simp [P]
  | @step r a b s t e u v h1 h2 h ih =>
    simp only [P,Matrix.mul_assoc]
    have he := trans x r a b s t h1 h2
    simp only [Matrix.mul_assoc] at he
    rw [he,← Matrix.mul_assoc (P x v), ih]
    simp only [Matrix.mul_assoc]

theorem chain_stats {r b : F} {u v : List F} (h : Chain r b u v) (hz : ∀ x ∈ u, x ≠ 0) :
    v.length = 2*u.length ∧ (∀ x ∈ v, x ≠ 0) := by
  induction h with
  | nil => simp
  | @step r a b s t e u v h1 h2 h ih =>
    simp only [List.forall_mem_cons,mul_ne_zero_iff] at hz
    obtain ⟨hl,hv⟩ := ih hz.2.2
    simp only [List.length_cons,List.forall_mem_cons]
    exact ⟨by omega, neg_ne_zero.mpr hz.1.1, hz.2.1.1,hz.1.2, neg_ne_zero.mpr hz.2.1.2,hv⟩

theorem trace_similar {R : Type} [CommRing R] [IsDomain R] (A B U : Matrix (Fin 2) (Fin 2) R)
    (hh : A*U = U*B) (hu : U.det ≠ 0) : A.trace = B.trace := by
  apply mul_left_cancel₀ hu
  have e := congrArg (fun Z : Matrix (Fin 2) (Fin 2) R => (U.adjugate * Z).trace) hh
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm (_ * A),
    ← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.adjugate_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at e
  exact e
end LUJac

theorem lu_dyadic_lift {F : Type} [Field F] {r : F} {u v : List F}
    (h : LUJac.Chain r r u v) (hu : LUJac.Valid u) : LUJac.Valid v := by
  obtain ⟨hl,hz⟩ := LUJac.chain_stats h hu.1
  refine ⟨hz,?_⟩
  intro x hx
  have hx' : 0 < (x^2).natDegree := by rw [Polynomial.natDegree_pow]; omega
  have hne : (LUJac.H x r).det ≠ 0 := by
    simp only [LUJac.H,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,mul_zero,sub_zero]
    apply mul_ne_zero
    · exact fun e => by simp [e] at hx
    · exact sub_ne_zero.mpr fun e => by simp [e] at hx'
  rw [LUJac.trace_similar _ _ _ (LUJac.chain_id h x) hne,hu.2 _ hx',hl,pow_mul]
