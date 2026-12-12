import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_orbit_trace

Topic: graphs   Node: 35093cfad31d

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

In a commutative domain R let z be a primitive nth root of unity with n positive. For fixed x,h,b in R take the product, in reverse orbit order, of the matrices with rows (x(1−y),−hy) and (1,0) for y=b,bz,…,bz^(n−1). Its trace is x^n times the product of the factors 1−y.
-/

namespace LUTorus
open Polynomial
variable {R : Type} [CommRing R]

noncomputable section
def B (x h y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![x*(1-y), -(h*y); 1,0]
def Q (x h z : R) : R → ℕ → Matrix (Fin 2) (Fin 2) R
  | _, 0 => 1
  | b, n+1 => Q x h z (b*z) n * B x h b

def L (z : R) : R → ℕ → R
  | _, 0 => 1
  | b,n+1 => L z (b*z) n * (1-b)

theorem qrotate (x h z b : R) (n : ℕ) :
    B x h (b*z^n) * Q x h z b n = Q x h z (b*z) n * B x h b := by
  induction n generalizing b with
  | zero => simp [Q]
  | succ n ih =>
    rw [Q,Q,← Matrix.mul_assoc,pow_succ',← mul_assoc,ih,Matrix.mul_assoc]

theorem lrotate (z b : R) (n : ℕ) :
    (1-b*z^n) * L z b n = L z (b*z) n * (1-b) := by
  induction n generalizing b with
  | zero => simp [L]
  | succ n ih => rw [L,L,← mul_assoc,pow_succ',← mul_assoc,ih,mul_assoc]

def gap (x h z b : R) (n : ℕ) : R := (Q x h z b n).trace - x^n * L z b n

theorem invariant (x h z b : R) (n : ℕ) (hz : z^n=1) :
    gap x h z (b*z) n = gap x h z b n := by
  unfold gap
  by_cases hn : n = 0
  · subst n; simp [Q,L]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have he := qrotate x h z (b*z) n
    have hl := lrotate z (b*z) n
    rw [mul_assoc,← pow_succ',hz,mul_one] at he hl
    rw [Q,L,← he,← hl,Q,L,Matrix.trace_mul_comm,mul_comm (1-b)]

theorem map_Q {S : Type} [CommRing S] (f : R →+* S) (x h z b : R) (n : ℕ) :
    f.mapMatrix (Q x h z b n) = Q (f x) (f h) (f z) (f b) n := by
  induction n generalizing b with
  | zero => simp [Q]
  | succ n ih =>
    rw [Q,map_mul,ih,map_mul,Q]
    congr 1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,B]

theorem map_L {S : Type} [CommRing S] (f : R →+* S) (z b : R) (n : ℕ) :
    f (L z b n) = L (f z) (f b) n := by
  induction n generalizing b with
  | zero => simp [L]
  | succ n ih => rw [L,map_mul,ih,map_mul,map_sub,map_one,L]

theorem eval_gap (x h z b t : R) (n : ℕ) :
    (gap (C x) (C h) (C z) (C b*X) n).eval t = gap x h z (b*t) n := by
  have e (M : Matrix (Fin 2) (Fin 2) R[X]) :
      M.trace.eval t = ((evalRingHom t).mapMatrix M).trace := by
    simp [Matrix.trace_fin_two,RingHom.mapMatrix_apply]
  unfold gap
  rw [eval_sub,e,map_Q,eval_mul,eval_pow]
  have he := map_L (evalRingHom t) (C z) (C b*X) n
  simp at he
  rw [he]
  simp

theorem zero_gap (x h z : R) (n : ℕ) (hn : 0 < n) :
    gap x h z 0 n = 0 := by
  have aux (j : ℕ) : Q x h z 0 (j+1) = !![x^(j+1),0;x^j,0] ∧ L z 0 (j+1) = 1 := by
    induction j with
    | zero => simp [Q,B,L]
    | succ j ih => rw [Q,L,zero_mul,ih.1,ih.2]; simp [B,pow_succ]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [gap,(aux j).1,(aux j).2,Matrix.trace_fin_two]

end
end LUTorus

namespace LUTorus
open Polynomial
variable {R : Type} [CommRing R]
noncomputable section
def A (x h z b : R) (n : ℕ) := Q (C x) (C h) (C z) (C b*X) n
def W (x z b : R) (n : ℕ) := (C x)^n * L (C z) (C b*X) n

theorem A_succ (x h z b : R) (n : ℕ) (i : Fin 2) :
    A x h z b (n+1) i 0 = A x h z (b*z) n i 0 * C x -
      A x h z (b*z) n i 0 * C (x*b) * X + A x h z (b*z) n i 1 ∧
    A x h z b (n+1) i 1 = -(A x h z (b*z) n i 0 * C (h*b) * X) := by
  have e : C b*X*C z=C (b*z)*X := by rw [map_mul];ring
  unfold A
  rw [Q,e]
  simp [B,Matrix.mul_apply,Fin.sum_univ_two]
  constructor <;> ring

theorem W_succ (x z b : R) (n : ℕ) :
    W x z b (n+1) = W x z (b*z) n * C x - W x z (b*z) n * C (x*b) * X := by
  unfold W
  rw [L,show C b*X*C z=C (b*z)*X by rw [map_mul];ring,map_mul _ x b,pow_succ]
  ring

theorem tops (x h z b : R) (n : ℕ) :
    (A x h z b n 0 0).coeff n = (W x z b n).coeff n ∧
    (∀ i j k, n < k → (A x h z b n i j).coeff k = 0) ∧
    (∀ k, n < k → (W x z b n).coeff k = 0) ∧
    (A x h z b n 1 0).coeff n = 0 ∧ (0 < n → (A x h z b n 1 1).coeff n = 0) := by
  induction n generalizing b with
  | zero =>
    refine ⟨by simp [A,Q,W,L],?_,?_,by simp [A,Q],by simp⟩
    · intro i j k hk
      simp [A,Q,Matrix.one_apply]
      split <;> simp [coeff_one,hk.ne']
    · intro k hk
      simp [W,L,coeff_one,hk.ne']
  | succ n ih =>
    obtain ⟨ht,hA,hW,h10,_⟩ := ih (b*z)
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [(A_succ ..).1,W_succ,coeff_add,coeff_sub,coeff_sub,
        coeff_mul_C,coeff_mul_X,coeff_mul_C,coeff_mul_C,coeff_mul_X,coeff_mul_C,
        ht,hA _ _ _ (by omega),hA _ _ _ (by omega),hW (n+1) (by omega)]
      ring
    · rintro i j (_|k) hk
      · omega
      fin_cases j
      · change (A x h z b (n+1) i 0).coeff (k+1) = 0
        rw [(A_succ ..).1,coeff_add,coeff_sub,coeff_mul_C,coeff_mul_X,coeff_mul_C,
          hA _ _ _ (by omega),hA _ _ _ (by omega),hA _ _ _ (by omega)]
        ring
      · change (A x h z b (n+1) i 1).coeff (k+1) = 0
        rw [(A_succ ..).2,coeff_neg,coeff_mul_X,coeff_mul_C,hA _ _ _ (by omega)]
        ring
    · rintro (_|k) hk
      · omega
      rw [W_succ,coeff_sub,coeff_mul_C,coeff_mul_X,coeff_mul_C,hW _ (by omega),hW _ (by omega)]
      ring
    · rw [(A_succ ..).1,coeff_add,coeff_sub,coeff_mul_C,coeff_mul_X,coeff_mul_C,h10,
        hA _ _ _ (by omega),hA _ _ _ (by omega)]
      ring
    · intro _
      rw [(A_succ ..).2,coeff_neg,coeff_mul_X,coeff_mul_C,h10]
      ring
end
end LUTorus

theorem lu_orbit_trace {R : Type} [CommRing R] [IsDomain R] (x h z b : R) (n : ℕ)
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    (LUTorus.Q x h z b n).trace = x^n * LUTorus.L z b n := by
  classical
  let p := LUTorus.gap (Polynomial.C x) (Polynomial.C h) (Polynomial.C z)
    (Polynomial.C b*Polynomial.X) n
  have ht := LUTorus.tops x h z b n
  have hlo : ∀ j, n ≤ j → p.coeff j = 0 := by
    intro j hj
    change ((LUTorus.A x h z b n).trace - LUTorus.W x z b n).coeff j = 0
    rw [Polynomial.coeff_sub,Matrix.trace_fin_two,Polynomial.coeff_add]
    rcases hj.eq_or_lt with e|e
    · rw [← e,ht.1,ht.2.2.2.2 hn]; ring
    · rw [ht.2.1 _ _ _ e,ht.2.1 _ _ _ e,ht.2.2.1 _ e]; ring
  let q := p - Polynomial.C (LUTorus.gap x h z b n)
  have heval (j : ℕ) : p.eval (z^j) = LUTorus.gap x h z b n := by
    unfold p
    rw [LUTorus.eval_gap]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,← mul_assoc,LUTorus.invariant _ _ _ _ n hz.pow_eq_one,ih]
  have hzero : q = 0 := by
    by_contra hne
    let S := (Finset.range n).image (fun i => z^i)
    have hc : S.card = n := by
      rw [Finset.card_image_of_injOn,Finset.card_range]
      intro i hi j hj e
      exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
    have hle : S.card ≤ q.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro r hr
      change r ∈ S at hr
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      rw [Polynomial.mem_roots hne]
      simp [Polynomial.IsRoot,q,heval]
    rw [hc] at hle
    apply Polynomial.leadingCoeff_ne_zero.mpr hne
    change q.coeff q.natDegree = 0
    change (p - Polynomial.C _).coeff q.natDegree = 0
    rw [Polynomial.coeff_sub,hlo _ hle,Polynomial.coeff_C,if_neg (by omega),sub_self]
  have he := congrArg (Polynomial.eval (0:R)) hzero
  simp [q,p,LUTorus.eval_gap,LUTorus.zero_gap x h z n hn] at he
  exact sub_eq_zero.mp he
