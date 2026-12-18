import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_primitive_endpoint_degree

Topic: combinatorics   Node: b4ddba6ac65a

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

Let B satisfy the order-b transform signature and let D divide B, with D(0,z)=1 and H the x primitive of D starting at zero. If H(1,z) divides (1+z)^d−1 for some positive d, then D(x,−1) is (1−x) to the full x degree of D.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiEndpoint
open Polynomial
noncomputable section
local notation "R" => Polynomial ℝ
local notation "B" => Polynomial (Polynomial ℝ)

lemma divisors (p : R) (d : ℕ) (hd : 0 < d) (hp : p ∣ (1+X)^d-1) :
    |p.eval (-1)| = |p.leadingCoeff| := by
  let i := algebraMap ℝ ℂ
  let q := p.map i
  have hv : q ∣ (1+X)^d-1 := by
    simpa [q] using map_dvd (mapRingHom i) hp
  have prod (l : Multiset ℂ) (hl : ∀ z ∈ l, (1+z)^d = 1) :
      ‖(l.map ((-1:ℂ) - ·)).prod‖ = 1 := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons z l ih =>
      have h := Complex.norm_eq_one_of_pow_eq_one (hl _ (Multiset.mem_cons_self _ _)) hd.ne'
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,
        ih (fun y hy => hl _ (Multiset.mem_cons_of_mem hy)),mul_one,
        show (-1:ℂ) - z = -(1+z) by ring,norm_neg,h]
  have h : ‖q.eval (-1)‖ = ‖q.leadingCoeff‖ := by
    rw [(IsAlgClosed.splits q).eval_eq_prod_roots, norm_mul,prod q.roots, mul_one]
    intro z hz
    have a := eval_eq_zero_of_dvd_of_eval_eq_zero hv (isRoot_of_mem_roots hz)
    simpa only [eval_sub,eval_pow,eval_add,eval_X,eval_one,sub_eq_zero] using a
  have h' : q.eval (-1) = i (p.eval (-1)) := by
    rw [←eval_map_apply]; simp [q]
  rw [h',show q.leadingCoeff = i p.leadingCoeff from leadingCoeff_map i] at h
  simpa [i] using h

lemma exact_pow (p q : R) (a : ℝ) (k : ℕ) (hq : Prime q) (e : p ∣ q^k)
    (hp : p.eval a = 1) (h : q.eval a = 1) : ∃ i : ℕ, p = q^i := by
  obtain ⟨i,_,u,hu⟩ := (dvd_prime_pow hq k).mp e
  have d : (u.val : R).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit u.isUnit
  have hz := congrArg (eval a) hu
  rw [eval_mul,hp,eval_pow,h,one_pow,one_mul] at hz
  have e1 := eq_C_of_natDegree_eq_zero d
  rw [e1,eval_C] at hz
  rw [hz,C_1] at e1
  exact ⟨i,by simpa [e1] using hu⟩

lemma transpose (p : B) (m n : ℕ) :
    ((Bivariate.swap p).coeff m).coeff n = (p.coeff n).coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => simp only [map_add,coeff_add,ih,ij]
  | monomial i a =>
    induction a using Polynomial.induction_on' with
    | add a b ih ij => simp only [map_add,coeff_add,ih,ij]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : i = n <;> by_cases hj : j = m <;>
        simp [coeff_monomial,hi,hj]

lemma transpose_bound (p : B) (i : ℕ) :
    ((Bivariate.swap p).coeff i).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [transpose,coeff_eq_zero_of_natDegree_lt hk,coeff_zero]

lemma transpose_eval (p : B) (a : ℝ) :
    (Bivariate.swap p).map (evalRingHom a) = p.eval (C a) := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => rw [map_add,Polynomial.map_add,ih,ij,eval_add]
  | monomial i r =>
    rw [Bivariate.swap_monomial,Polynomial.map_mul,map_C,Polynomial.map_map]
    have eq : (evalRingHom a).comp (C : ℝ →+* R) = RingHom.id ℝ := by ext; simp
    rw [eq,Polynomial.map_id,eval_monomial]; simp

lemma transpose_deriv (p : B) (i : ℕ) :
    derivative ((Bivariate.swap p).coeff i) = (Bivariate.swap (derivative p)).coeff i := by
  ext n
  rw [coeff_derivative,transpose,transpose,coeff_derivative]
  simp only [mul_add,mul_one,coeff_add,coeff_mul_natCast]
lemma transpose_lead (p q : B) (n : ℕ)
    (hp : p ≠ 0) (hq : q ≠ 0) (de : (p*q).natDegree = n)
    (ld : (Bivariate.swap (p*q)).leadingCoeff = X^n)
    (o : (p.eval 1).leadingCoeff = 1) :
    (Bivariate.swap p).leadingCoeff = X^p.natDegree := by
  rw [map_mul,leadingCoeff_mul] at ld
  rw [natDegree_mul hp hq] at de
  let g := (Bivariate.swap p).leadingCoeff
  have t := congrArg natDegree ld
  have nz : g ≠ 0 := leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hp)
  have nz' : (Bivariate.swap q).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hq)
  rw [natDegree_mul nz nz',natDegree_X_pow] at t
  have a : g.natDegree ≤ p.natDegree := transpose_bound _ _
  have b : (Bivariate.swap q).leadingCoeff.natDegree ≤ q.natDegree := transpose_bound _ _
  have cn : g.natDegree = p.natDegree := by change g.natDegree + _ = n at t; omega
  have dvd : g ∣ X^n := ⟨_,ld.symm⟩
  have h : g.eval 1 ≠ 0 := by
    intro z
    have := eval_eq_zero_of_dvd_of_eval_eq_zero dvd z
    simp at this
  have e := leadingCoeff_map_of_leadingCoeff_ne_zero (p := Bivariate.swap p) (evalRingHom 1) h
  rw [transpose_eval,C_1,o] at e
  obtain ⟨i,hi⟩ := exact_pow g X 1 n prime_X dvd e.symm (by simp)
  rw [hi,natDegree_X_pow] at cn
  exact hi.trans (by rw [cn])

lemma primitive_injective (p q : R) (h : derivative p = derivative q) (e : p.eval 0 = q.eval 0) :
    p = q := by
  have t := eq_C_of_derivative_eq_zero (p := p-q) (by rw [map_sub,h,sub_self])
  rw [coeff_zero_eq_eval_zero,eval_sub,e,sub_self,C_0] at t
  exact sub_eq_zero.mp t

lemma primitive_top (p : R) (n : ℕ) (e : p.eval 0 = 0) (h : derivative p = X^n) :
    p.eval 1 = 1 / ((n:ℝ)+1) := by
  have ne : (n:ℝ) + 1 ≠ 0 := by positivity
  apply (eq_div_iff ne).mpr
  have eq : p * C ((n:ℝ)+1) = X^(n+1) := by
    apply primitive_injective
    · simp [derivative_X_pow,h,mul_comm]
    simp [e]
  simpa using congrArg (eval 1) eq

lemma primitive_bottom (p : R) (n : ℕ) (e : p.eval 0 = 0) (h : derivative p = (1-X)^n) :
    p.eval 1 = 1 / ((n:ℝ)+1) := by
  have ne : (n:ℝ) + 1 ≠ 0 := by positivity
  apply (eq_div_iff ne).mpr
  have eq : p * C ((n:ℝ)+1) = 1 - (1-X)^(n+1) := by
    apply primitive_injective
    · simp [derivative_pow,h,mul_comm]
    simp [e]
  simpa using congrArg (eval 1) eq

lemma top (p : B) (h : p.eval 0 = 0) (s : ℕ)
    (le : (Bivariate.swap (derivative p)).leadingCoeff = X^s) :
    (p.eval 1).leadingCoeff = 1 / ((s:ℝ)+1) := by
  let n := (Bivariate.swap (derivative p)).natDegree
  have e (i : ℕ) : ((Bivariate.swap p).coeff i).eval 0 = 0 := by
    rw [←coeff_zero_eq_eval_zero,transpose,coeff_zero_eq_eval_zero,h,coeff_zero]
  have ub : (Bivariate.swap p).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    apply primitive_injective
    · rw [transpose_deriv,coeff_eq_zero_of_natDegree_lt hi,map_zero]
    rw [e,eval_zero]
  have f : ((Bivariate.swap p).coeff n).eval 1 = 1 / ((s:ℝ)+1) :=
    primitive_top _ _ (e n) ((transpose_deriv p n).trans le)
  have eq : p.eval 1 = (Bivariate.swap p).map (evalRingHom 1) := by rw [transpose_eval,C_1]
  have co : (p.eval 1).coeff n = 1 / ((s:ℝ)+1) := by rw [eq,coeff_map]; exact f
  have cn : (p.eval 1).natDegree = n := by
    apply le_antisymm
    · rw [eq]; exact natDegree_map_le.trans ub
    exact le_natDegree_of_ne_zero (by rw [co]; positivity)
  rw [leadingCoeff,cn,co]

end
end BonsaiEndpoint

theorem bonsai_primitive_endpoint_degree (B D H : Polynomial (Polynomial ℝ)) (b d : ℕ)
    (e : Prop) (hb : is_bonsai_transform_signature B b e) (hd : 0 < d)
    (h0 : H.eval 0 = 0) (h1 : D.eval 0 = 1) (dh : Polynomial.derivative H = D)
    (div : D ∣ B) (unit : H.eval 1 ∣ (1+Polynomial.X)^d-1) :
    D.map (Polynomial.evalRingHom (-1:ℝ)) = (1-Polynomial.X)^D.natDegree := by
  obtain ⟨deg,bo,bt,bz,⟨t,bm⟩,bl,_⟩ := hb
  have nd : D ≠ 0 := by intro z; simp [z] at h1
  have nb : B ≠ 0 := by intro z; simp [z] at bo
  have a0 : D.map (evalRingHom (0:ℝ)) = 1 := by
    have div0 := map_dvd (mapRingHom (evalRingHom (0:ℝ))) div
    change D.map _ ∣ B.map _ at div0
    rw [bz] at div0
    have deg0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one div0)
    have eq := eq_C_of_natDegree_eq_zero deg0
    rwa [coeff_zero_eq_eval_zero,eval_zero_map,h1,map_one,C_1] at eq
  have a1 : (D.eval 1).leadingCoeff = 1 := by
    have dvd := _root_.map_dvd (evalRingHom 1) div
    change D.eval 1 ∣ B.eval 1 at dvd
    rw [bt] at dvd
    have ev : (D.eval 1).eval 0 = 1 := by
      change (evalRingHom (0:ℝ)) _ = _
      rw [←eval_one_map,a0,eval_one]
    have pr : Prime (1+X : Polynomial ℝ) := by
      simpa [add_comm] using prime_X_sub_C (-1:ℝ)
    obtain ⟨i,hi⟩ := BonsaiEndpoint.exact_pow _ _ _ _ pr dvd ev (by simp)
    rw [hi,leadingCoeff_pow,add_comm,←C_1,leadingCoeff_X_add_C,one_pow]
  have dl : (Bivariate.swap D).leadingCoeff = X^D.natDegree := by
    obtain ⟨G,g⟩ := div
    rw [g] at nb deg bl
    exact BonsaiEndpoint.transpose_lead D G b nd (right_ne_zero_of_mul nb) deg bl a1
  have d1 := BonsaiEndpoint.top H h0 D.natDegree (by rw [dh,dl])
  let f := evalRingHom (-1:ℝ)
  have dvd := map_dvd (mapRingHom f) div
  change D.map f ∣ B.map f at dvd
  rw [bm] at dvd
  have pr : Prime (1-X : Polynomial ℝ) := by
    simpa using (prime_X_sub_C (1:ℝ)).neg
  obtain ⟨i,hi⟩ := BonsaiEndpoint.exact_pow _ _ 0 _ pr dvd (by rw [eval_zero_map,h1,map_one]) (by simp)
  have bot := BonsaiEndpoint.primitive_bottom (H.map f) i (by rw [eval_zero_map,h0,map_zero])
    (by rw [derivative_map,dh,hi])
  rw [eval_one_map] at bot
  have c := BonsaiEndpoint.divisors _ d hd unit
  change |f (H.eval 1)| = _ at c
  rw [bot,d1,abs_of_pos (by positivity),abs_of_pos (by positivity),
    div_eq_div_iff (by positivity) (by positivity),one_mul,one_mul] at c
  have eq : D.natDegree = i := by exact_mod_cast (add_right_cancel c)
  rw [eq]
  exact hi
