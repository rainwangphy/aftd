import AFTD.Prelude
import AFTD.Kb.Tcs.LuOrbitTrace
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_matrix_orbit

Topic: graphs   Node: 0bbd8596e21f

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let A and B be two singular 2 by 2 matrices of equal trace t over a commutative domain R. Let n be positive, z a primitive nth root of unity and b any element of R. The trace of the reverse product of A − b z^i B for i from 0 to n−1 is t^n times the product of 1 − b z^i over the same range.
-/

namespace LUSplice
open Polynomial
variable {R : Type} [CommRing R]
noncomputable section

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def orbit (A B : Mat R) (z : R) : R → ℕ → Mat R
  | _,0 => 1
  | b,n+1 => orbit A B z (b*z) n * (A-b • B)

lemma orbit_rotate (A B : Mat R) (z b : R) (n : ℕ) :
    (A-(b*z^n) • B) * orbit A B z b n = orbit A B z (b*z) n * (A-b • B) := by
  induction n generalizing b with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit,orbit,← Matrix.mul_assoc,pow_succ',← mul_assoc,ih,Matrix.mul_assoc]

def errorTerm (A B : Mat R) (x z b : R) (n : ℕ) :=
  (orbit A B z b n).trace - x^n * LUTorus.L z b n

lemma invariant (A B : Mat R) (x z b : R) (n : ℕ) (hz : z^n=1) :
    errorTerm A B x z (b*z) n = errorTerm A B x z b n := by
  unfold errorTerm
  rcases n with _|n
  · simp [orbit,LUTorus.L]
  have he := orbit_rotate A B z (b*z) n
  have hl := LUTorus.lrotate z (b*z) n
  rw [mul_assoc,← pow_succ',hz,mul_one] at he hl
  rw [orbit,LUTorus.L,← he,← hl,orbit,LUTorus.L,Matrix.trace_mul_comm,mul_comm (1-b)]

lemma map_orbit {S : Type} [CommRing S] (f : R →+* S) (A B : Mat R) (z b : R) (n : ℕ) :
    f.mapMatrix (orbit A B z b n) = orbit (f.mapMatrix A) (f.mapMatrix B) (f z) (f b) n := by
  induction n generalizing b with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit,map_mul,ih,map_mul,orbit,map_sub]
    congr 2
    ext i j
    simp [RingHom.mapMatrix_apply]

lemma map_error {S : Type} [CommRing S] (f : R →+* S) (A B : Mat R) (x z b : R) (n : ℕ) :
    f (errorTerm A B x z b n) =
      errorTerm (f.mapMatrix A) (f.mapMatrix B) (f x) (f z) (f b) n := by
  have e (M : Mat R) : f M.trace = (f.mapMatrix M).trace := by
    simp [Matrix.trace_fin_two,RingHom.mapMatrix_apply]
  unfold errorTerm
  rw [map_sub,e,map_orbit,map_mul,map_pow,LUTorus.map_L]

lemma eval_error (A B : Mat R) (x z b t : R) (n : ℕ) :
    (errorTerm (C.mapMatrix A) (C.mapMatrix B) (C x) (C z) (C b*X) n).eval t =
      errorTerm A B x z (b*t) n := by
  have e (M : Mat R) : (evalRingHom t).mapMatrix (C.mapMatrix M) = M := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  have h := map_error (evalRingHom t) (C.mapMatrix A) (C.mapMatrix B) (C x) (C z) (C b*X) n
  rw [e,e] at h
  simpa using h

lemma power_trace (A : Mat R) (ha : A.det = 0) (n : ℕ) (hn : 0 < n) :
    (A^n).trace = A.trace^n := by
  have hh (j : ℕ) : A^(j+1) = A.trace^j • A := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,Matrix.smul_mul,LUWalk.cayley,ha,zero_smul,sub_zero,smul_smul,pow_succ]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hh,Matrix.trace_smul,smul_eq_mul,pow_succ]

lemma zero_error (A B : Mat R) (z : R) (n : ℕ) (hn : 0 < n) (ha : A.det = 0) :
    errorTerm A B A.trace z 0 n = 0 := by
  have e (j : ℕ) : orbit A B z 0 j = A^j ∧ LUTorus.L z 0 j = 1 := by
    induction j with
    | zero => simp [orbit,LUTorus.L]
    | succ j ih => simp [orbit,LUTorus.L,ih.1,ih.2,pow_succ]
  rw [errorTerm,(e n).1,(e n).2,power_trace A ha n hn,mul_one,sub_self]

def top (z : R) : R → ℕ → R
  | _,0 => 1
  | b,n+1 => top z (b*z) n * (-b)

def T (A B : Mat R) (z b : R) (n : ℕ) :=
  orbit (C.mapMatrix A) (C.mapMatrix B) (C z) (C b*X) n

lemma T_step (A B : Mat R) (z b : R) (n : ℕ) (i j : Fin 2) :
    T A B z b (n+1) i j =
      ∑ k, (T A B z (b*z) n i k * C (A k j) -
        T A B z (b*z) n i k * C (b * B k j) * X) := by
  unfold T
  rw [orbit,show C b*X*C z = C (b*z)*X by rw [map_mul];ring,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,
    Matrix.map_apply,map_mul]
  ring

lemma coeff_T (A B : Mat R) (z b : R) (n : ℕ) (i j : Fin 2) :
    (T A B z b n i j).coeff n = top z b n * (B^n) i j ∧
      ∀ l : ℕ, n < l → (T A B z b n i j).coeff l = 0 := by
  induction n generalizing b j with
  | zero =>
    constructor
    · simp [T,top,orbit,Matrix.one_apply];split <;> simp
    · intro l hl
      simp [T,orbit,Matrix.one_apply];split <;> simp [coeff_one,hl.ne']
  | succ n ih =>
    rw [T_step]
    constructor
    · rw [finsetSum_coeff,top,pow_succ,Matrix.mul_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_sub,coeff_mul_X,coeff_mul_C,coeff_mul_C,(ih (b*z) k).1,(ih (b*z) k).2 _ (by omega)]
      ring
    · rintro (_|l) hl
      · omega
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [coeff_sub,coeff_mul_X,coeff_mul_C,coeff_mul_C,(ih (b*z) k).2 _ (by omega),
        (ih (b*z) k).2 _ (by omega)]
      ring

lemma coeff_W (x z b : R) (n : ℕ) :
    (LUTorus.W x z b n).coeff n = top z b n * x^n := by
  induction n generalizing b with
  | zero => simp [LUTorus.W,top,LUTorus.L]
  | succ n ih =>
    rw [LUTorus.W_succ,coeff_sub,coeff_mul_X,coeff_mul_C,coeff_mul_C,ih,
      (LUTorus.tops x 0 z (b*z) n).2.2.1 _ (by omega),top,pow_succ]
    ring
end
end LUSplice

open Polynomial LUSplice in
theorem lu_matrix_orbit {R : Type} [CommRing R] [IsDomain R] (A B : Mat R)
    (ha : A.det = 0) (hb : B.det = 0) (ht : B.trace = A.trace)
    (z b : R) (n : ℕ) (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    (orbit A B z b n).trace = A.trace^n * LUTorus.L z b n := by
  classical
  let p := errorTerm (C.mapMatrix A) (C.mapMatrix B) (C A.trace) (C z) (C b*X) n
  have hlo : ∀ j, n ≤ j → p.coeff j = 0 := by
    intro j hj
    change ((T A B z b n).trace - LUTorus.W A.trace z b n).coeff j = 0
    rw [coeff_sub,Matrix.trace_fin_two,coeff_add]
    rcases hj.eq_or_lt with e|e
    · rw [← e,(coeff_T ..).1,(coeff_T ..).1,← mul_add,← Matrix.trace_fin_two,
        power_trace B hb n hn,ht,coeff_W,sub_self]
    · rw [(coeff_T ..).2 _ e,(coeff_T ..).2 _ e,
        (LUTorus.tops A.trace 0 z b n).2.2.1 _ e];ring
  let q := p - C (errorTerm A B A.trace z b n)
  have heval (j : ℕ) : p.eval (z^j) = errorTerm A B A.trace z b n := by
    unfold p
    rw [eval_error]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,← mul_assoc,invariant _ _ _ _ _ n hz.pow_eq_one,ih]
  have hzero : q = 0 := by
    by_contra hne
    let S := (Finset.range n).image (fun i => z^i)
    have hc : S.card = n := by
      rw [Finset.card_image_of_injOn,Finset.card_range]
      intro i hi j hj e
      exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
    have hle : S.card ≤ q.natDegree := by
      apply card_le_degree_of_subset_roots
      intro r hr
      change r ∈ S at hr
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      rw [mem_roots hne]
      simp [IsRoot,q,heval]
    rw [hc] at hle
    apply leadingCoeff_ne_zero.mpr hne
    change (p - C _).coeff q.natDegree = 0
    rw [coeff_sub,hlo _ hle,coeff_C,if_neg (by omega),sub_self]
  have he := congrArg (Polynomial.eval (0:R)) hzero
  simp only [q,p,eval_sub,eval_error,mul_zero,zero_error A B z n hn ha,eval_C,eval_zero,zero_sub,neg_eq_zero] at he
  exact sub_eq_zero.mp he
