import AFTD.Prelude
import AFTD.Kb.Tcs.LuTridiagonalCubicLift
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# lu_tridiagonal_pair_lift

Topic: graphs   Node: 8db9a958bbfa

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Cubic substitution of cyclic tridiagonal transfers, experiments 65955, 65957, 65959 and 65962.

If a closed splitting writes every pair as (y+s,r y) with nonzero r,y,s and updates r to s, the resulting list of successive y,s is twice as long and has pure Jacobi trace whenever the paired transfer has pure trace. For the induction with distinct endpoints take the frame with rows (X,0),(1,r). The two output transfers times that frame equal the frame at s times the input at X². Use LUJac.trace_similar and LUFold.valid_of_X.
-/

open Polynomial LUPot in
private theorem lu_tridiagonal_pair_lift_len_hz {F : Type} [Field F]
    {r b : F} {l : List (F × F)} {u : List F} (h : Split r b l u) :
    u.length = 2 * l.length ∧ (∀ c ∈ u, c ≠ 0) := by
  induction h with
  | nil r =>
      simp
  | step hy hs tail ih =>
      constructor
      · simp [List.length_cons, ih.1]
        omega
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact hy
        · exact hs
        · exact ih.2 c hc

open Polynomial LUPot in
private theorem lu_tridiagonal_pair_lift_frame {F : Type} [Field F]
    (x : Polynomial F) (r s y : F) :
    LUJac.M x s * LUJac.M x y * !![x, 0; 1, Polynomial.C r] =
      !![x, 0; 1, Polynomial.C s] *
        LUJac.M (x ^ 2 - Polynomial.C (y + s)) (r * y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [LUJac.M.eq_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open Polynomial LUPot in
private theorem lu_tridiagonal_pair_lift_transfer {F : Type} [Field F]
    {r b : F} {l : List (F × F)} {u : List F}
    (h : Split r b l u) (x : Polynomial F) :
    LUJac.P x u * !![x, 0; 1, Polynomial.C r] =
      !![x, 0; 1, Polynomial.C b] * LUPot.P (x ^ 2) l := by
  induction h with
  | nil r =>
      rw [LUJac.P.eq_1, LUPot.P.eq_1, Matrix.one_mul, Matrix.mul_one]
  | step hy hs tail ih =>
      rename_i r0 s0 b0 y0 l0 u0
      rw [LUJac.P.eq_2, LUJac.P.eq_2, LUPot.P.eq_2]
      let P0 : Matrix (Fin 2) (Fin 2) (Polynomial F) := LUJac.P x u0
      let Us : Matrix (Fin 2) (Fin 2) (Polynomial F) := !![x, 0; 1, Polynomial.C s0]
      let Ur : Matrix (Fin 2) (Fin 2) (Polynomial F) := !![x, 0; 1, Polynomial.C r0]
      let Ub : Matrix (Fin 2) (Fin 2) (Polynomial F) := !![x, 0; 1, Polynomial.C b0]
      let Q : Matrix (Fin 2) (Fin 2) (Polynomial F) := LUPot.P (x ^ 2) l0
      let Mp : Matrix (Fin 2) (Fin 2) (Polynomial F) :=
        LUJac.M ((x ^ 2) - Polynomial.C (y0 + s0)) (r0 * y0)
      calc
        ((P0 * LUJac.M x s0) * LUJac.M x y0) * Ur
            = (P0 * LUJac.M x s0) * (LUJac.M x y0 * Ur) :=
                Matrix.mul_assoc (P0 * LUJac.M x s0) (LUJac.M x y0) Ur
        _ = P0 * (LUJac.M x s0 * (LUJac.M x y0 * Ur)) :=
                Matrix.mul_assoc P0 (LUJac.M x s0) (LUJac.M x y0 * Ur)
        _ = P0 * ((LUJac.M x s0 * LUJac.M x y0) * Ur) :=
                congrArg (fun z => P0 * z)
                  (Matrix.mul_assoc (LUJac.M x s0) (LUJac.M x y0) Ur).symm
        _ = P0 * (Us * Mp) :=
                congrArg (fun z => P0 * z) (lu_tridiagonal_pair_lift_frame x r0 s0 y0)
        _ = (P0 * Us) * Mp :=
                (Matrix.mul_assoc P0 Us Mp).symm
        _ = (Ub * Q) * Mp :=
                congrArg (fun z => z * Mp) ih
        _ = Ub * (Q * Mp) :=
                Matrix.mul_assoc Ub Q Mp

open Polynomial LUPot in
private theorem lu_tridiagonal_pair_lift_P_map {F : Type} [Field F]
    (φ : Polynomial F →+* Polynomial F)
    (hφ : ∀ a : F, φ (Polynomial.C a) = Polynomial.C a)
    (x : Polynomial F) (l : List (F × F)) :
    Matrix.map (LUPot.P x l) ⇑φ = LUPot.P (φ x) l := by
  induction l with
  | nil =>
      rw [LUPot.P.eq_1, LUPot.P.eq_1]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.map, Matrix.one_apply]
  | cons dc l0 ih =>
      rcases dc with ⟨d, c⟩
      rw [LUPot.P.eq_2, LUPot.P.eq_2]
      rw [Matrix.map_mul]
      rw [ih]
      congr 1
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.map, LUJac.M.eq_def, hφ, map_sub]

open Polynomial LUPot in
private theorem lu_tridiagonal_pair_lift_trace_map {F : Type} [Field F]
    (φ : Polynomial F →+* Polynomial F)
    (A : Matrix (Fin 2) (Fin 2) (Polynomial F)) :
    (Matrix.map A ⇑φ).trace = φ A.trace := by
  simp [Matrix.trace_fin_two, Matrix.map, map_add]

open Polynomial LUPot in
theorem lu_tridiagonal_pair_lift {F : Type} [Field F] {l : List (F × F)}
    {r : F} {u : List F} (hr : r ≠ 0) (h : Split r r l u)
    (ht : (P X l).trace = X^l.length) :
    u.length = 2*l.length ∧ LUJac.Valid u := by
  have hlen_hz := lu_tridiagonal_pair_lift_len_hz h
  have h_len : u.length = 2 * l.length := hlen_hz.1
  have h_zero : ∀ c ∈ u, c ≠ 0 := hlen_hz.2
  let U : Matrix (Fin 2) (Fin 2) (Polynomial F) :=
    !![Polynomial.X, 0; 1, Polynomial.C r]
  have htrans0 := lu_tridiagonal_pair_lift_transfer h Polynomial.X
  have htrans : LUJac.P Polynomial.X u * U =
      U * LUPot.P (Polynomial.X ^ 2) l := by
    simpa [U] using htrans0
  have hX : (Polynomial.X : Polynomial F) ≠ 0 := Polynomial.X_ne_zero
  have hCr : Polynomial.C r ≠ 0 := by
    intro h0
    exact hr ((Polynomial.C_eq_zero).mp h0)
  have hdet : U.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [U, hX, hCr]
  have htrace_sim : (LUJac.P Polynomial.X u).trace =
      (LUPot.P (Polynomial.X ^ 2) l).trace :=
    LUJac.trace_similar (LUJac.P Polynomial.X u)
      (LUPot.P (Polynomial.X ^ 2) l) U htrans hdet
  let φ : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom (Polynomial.C : F →+* Polynomial F) (Polynomial.X ^ 2)
  have hφC : ∀ a : F, φ (Polynomial.C a) = Polynomial.C a := by
    intro a
    simp [φ, Polynomial.eval₂_C]
  have hφX : φ Polynomial.X = Polynomial.X ^ 2 := by
    simp [φ, Polynomial.eval₂_X]
  have htrace_phi : φ ((LUPot.P Polynomial.X l).trace) =
      (LUPot.P (Polynomial.X ^ 2) l).trace := by
    rw [← lu_tridiagonal_pair_lift_trace_map φ (LUPot.P Polynomial.X l)]
    rw [lu_tridiagonal_pair_lift_P_map φ hφC Polynomial.X l]
    rw [hφX]
  have ht_phi := congrArg φ ht
  have hBtrace : (LUPot.P (Polynomial.X ^ 2) l).trace =
      Polynomial.X ^ (2 * l.length) := by
    rw [← htrace_phi, ht_phi]
    rw [map_pow]
    rw [hφX]
    exact (pow_mul Polynomial.X 2 l.length).symm
  have htraceA : (LUJac.P Polynomial.X u).trace = Polynomial.X ^ u.length := by
    rw [htrace_sim, hBtrace, ← h_len]
  exact ⟨h_len, LUFold.valid_of_X h_zero htraceA⟩
