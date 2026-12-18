import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.BonsaiSignatureNoInner
import AFTD.Kb.Tcs.BonsaiPrimitiveEndpointDegree
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_trunk_no_inner

Topic: combinatorics   Node: 598afcd83d8b

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9. Next step for unbounded branches. In a bounded deficit range every vertex with a larger descendant set is always represented in the ancestor union. It contributes a factor x(1+z).

Suppose P and B over the real polynomial ring in z satisfy the transform signatures of orders d and b, with at least one having nonzero coefficient of x. Let a be positive and c any natural. Over the rational function field in z, if x^a P is a polynomial in h and x^c B is the product of the derivative of h with a polynomial in h, then h has degree at most one.
-/

namespace BonsaiTrunk
open Polynomial
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
local notation "K" => RatFunc ℝ
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)


lemma clearBoth (L M : S) (hl : L.eval 0 = 0)
    (h u v : K[X]) (dh : 1 < h.natDegree) (hp : L.map ι = u.comp h)
    (hb : M.map ι = v.comp h * derivative h) :
    ∃ H : S, H.eval 0 = 0 ∧ H ∣ L ∧ derivative H ∣ M ∧
      ∃ y : K, y ≠ 0 ∧ H.map ι = C y * (h-C (h.eval 0)) := by
  have ni : derivative h ≠ 0 := derivative_ne_zero.mpr (by omega)
  have nx : h - C (h.eval 0) ≠ 0 := by
    intro z
    apply ni
    simpa using congrArg derivative z
  obtain ⟨H,pH,y,ny,hm⟩ := BonsaiCenter.clear _ nx
  have hz : H.eval 0 = 0 := by
    apply RatFunc.algebraMap_injective ℝ
    rw [←eval_zero_map,hm]; simp
  refine ⟨H,hz,?_,?_,y,ny,hm⟩
  · apply pH.dvd_of_fraction_map_dvd_fraction_map («K» := RatFunc ℝ)
    rw [hm,hp,IsUnit.mul_left_dvd (IsUnit.map C (isUnit_iff_ne_zero.mpr ny))]
    have dv := sub_dvd_eval_sub h (C (h.eval 0)) (u.map C)
    rw [←eval₂_eq_eval_map,←eval₂_eq_eval_map] at dv
    change h - C (h.eval 0) ∣ u.comp h - u.comp (C (h.eval 0)) at dv
    rwa [comp_C,←eval_comp,←hp,eval_zero_map,hl,map_zero,C_0,sub_zero,hp] at dv
  · apply (BonsaiCenter.primDeriv H pH hz).dvd_of_fraction_map_dvd_fraction_map
      («K» := RatFunc ℝ)
    have eq : (derivative H).map ι = C y * derivative h := by
      rw [←derivative_map,hm]; simp
    rw [eq,hb,IsUnit.mul_left_dvd (IsUnit.map C (isUnit_iff_ne_zero.mpr ny))]
    exact dvd_mul_left _ _


lemma avoid (H B : S) (c r : ℕ) (h0 : H.eval 0 = 0)
    (s : B.map (evalRingHom (-1:ℝ)) = (1-X)^r)
    (dv : derivative H ∣ X^c * B) :
    (H.eval 1).eval (-1) ≠ 0 := by
  intro z
  let f := evalRingHom (-1:ℝ)
  let p := H.map f
  have e : p.eval 0 = p.eval 1 := by
    rw [show p = H.map f from rfl,eval_zero_map,eval_one_map,h0,map_zero]
    exact z.symm
  obtain ⟨t,ht,dt⟩ := exists_deriv_eq_zero (f:=fun t => p.eval t) (show (0:ℝ)<1 by norm_num)
    p.continuous.continuousOn e
  rw [Polynomial.deriv] at dt
  have d := _root_.map_dvd (mapRingHom f) dv
  change (derivative H).map f ∣ (X^c * B).map f at d
  rw [←derivative_map,Polynomial.map_mul,Polynomial.map_pow,map_X,s] at d
  have h := eval_eq_zero_of_dvd_of_eval_eq_zero d dt
  rw [eval_mul,eval_pow,eval_X,eval_pow,eval_sub,eval_X,eval_one] at h
  exact (mul_ne_zero (pow_ne_zero _ ht.1.ne') (pow_ne_zero _ (sub_ne_zero.mpr ht.2.ne'))) h

lemma monomial (P H : S) (a d : ℕ)
    (po : P.eval 1 = (1+X)^d)
    (pz : P.map (evalRingHom (0:ℝ)) = 1)
    (pt : (Bivariate.swap P).leadingCoeff = X^d)
    (nz : (H.eval 1).eval (-1) ≠ 0) (dv : H ∣ X^a * P) :
    ∃ (k : ℕ) (y : ℝ), y ≠ 0 ∧ H = C (C y) * X^k := by
  have d1 := _root_.map_dvd (evalRingHom 1) dv
  change H.eval 1 ∣ (X^a * P).eval 1 at d1
  rw [eval_mul,eval_pow,eval_X,one_pow,one_mul,po] at d1
  have pr : Prime (1+X : R) := by simpa [add_comm] using prime_X_sub_C (-1:ℝ)
  have deg : (H.eval 1).natDegree = 0 := by
    obtain ⟨k,_,ass⟩ := (dvd_prime_pow pr d).mp d1
    obtain ⟨u,hu⟩ := ass.symm
    cases k with
    | zero => rw [←hu,pow_zero,one_mul]; exact natDegree_eq_zero_of_isUnit u.isUnit
    | succ k => exfalso; apply nz; rw [←hu]; simp
  have dl : (Bivariate.swap H).leadingCoeff ∣ X^(a+d) := by
    obtain ⟨G,g⟩ := dv
    use (Bivariate.swap G).leadingCoeff
    rw [←leadingCoeff_mul,←map_mul,←g,map_mul,map_pow,Bivariate.swap_Y,leadingCoeff_mul,
      leadingCoeff_pow,leadingCoeff_C,pt,pow_add]
  have ed : (Bivariate.swap H).leadingCoeff.eval 1 ≠ 0 := by
    intro h
    have := eval_eq_zero_of_dvd_of_eval_eq_zero dl h
    simp at this
  have dd := natDegree_map_of_leadingCoeff_ne_zero (p := Bivariate.swap H) (evalRingHom 1) ed
  rw [BonsaiEndpoint.transpose_eval,C_1,deg] at dd
  have sw := eq_C_of_natDegree_eq_zero dd.symm
  have eq : H = (H.map (evalRingHom (0:ℝ))).map C := by
    have hh := BonsaiEndpoint.transpose_eval (Bivariate.swap H) 0
    rw [Bivariate.swap_swap_apply,sw,eval_C] at hh
    rw [hh,←Bivariate.swap_C,←sw,Bivariate.swap_swap_apply]
  have d0 := _root_.map_dvd (mapRingHom (evalRingHom (0:ℝ))) dv
  change H.map (evalRingHom (0:ℝ)) ∣ (X^a * P).map (evalRingHom (0:ℝ)) at d0
  rw [Polynomial.map_mul,Polynomial.map_pow,map_X,pz,mul_one] at d0
  obtain ⟨k,_,ass⟩ := (dvd_prime_pow prime_X a).mp d0
  obtain ⟨u,hu⟩ := ass.symm
  have v := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  refine ⟨k,(u.val : R).coeff 0,?_,?_⟩
  · intro t
    rw [t,C_0] at v
    exact u.ne_zero v
  rw [eq,←hu,Polynomial.map_mul,Polynomial.map_pow,map_X,mul_comm]
  exact congrArg (fun t : R => t.map C * X^k) v |>.trans (by rw [map_C])


lemma adjacent (P : S) (p0 : P.eval 0 = 1) (p1 : P.coeff 1 ≠ 0)
    (a k : ℕ) (hk : 1 < k)
    (F : K[X]) (eq : X^a * P.map ι = F.comp (X^k)) : False := by
  have div (i : ℕ) (hi : P.coeff i ≠ 0) : k ∣ i+a := by
    by_contra nd
    have z := congrArg (fun p : K[X] => p.coeff (i+a)) eq
    change (X^a * P.map ι).coeff (i+a) = (expand K k F).coeff (i+a) at z
    rw [coeff_X_pow_mul,coeff_map,coeff_expand (show 0 < k by omega),if_neg nd] at z
    exact RatFunc.algebraMap_ne_zero hi z
  have t : k ∣ a := by simpa using div 0 (by rw [coeff_zero_eq_eval_zero,p0]; exact one_ne_zero)
  have u : k ∣ a+1 := by rw [Nat.add_comm]; exact div 1 p1
  exact hk.ne (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right t).mp u)).symm

lemma power (h : K[X]) (dh : 1 < h.natDegree)
    (H : S) (y : K) (ny : y ≠ 0) (hm : H.map ι = C y * (h-C (h.eval 0)))
    (k : ℕ) (z : ℝ) (nz : z ≠ 0) (he : H = C (C z) * X^k) :
    1 < k ∧ ∃ G : K[X], h = G.comp (X^k) := by
  have zz : ι (C z) ≠ 0 := RatFunc.algebraMap_ne_zero (C_ne_zero.mpr nz)
  rw [he,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X] at hm
  have dd := congrArg natDegree hm
  rw [natDegree_C_mul zz,natDegree_X_pow,natDegree_C_mul ny,natDegree_sub_C] at dd
  refine ⟨by omega,C (y⁻¹ * ι (C z)) * X + C (h.eval 0),?_⟩
  rw [add_comp,mul_comp,C_comp,X_comp,C_comp,map_mul,mul_assoc,hm,←mul_assoc,
      ←map_mul,inv_mul_cancel₀ ny,C_1,one_mul,sub_add_cancel]

lemma weighted (k : ℕ) (hk : 1 < k) (G v : K[X]) :
    ∃ F : K[X], X * (v.comp (G.comp (X^k)) * derivative (G.comp (X^k))) =
       F.comp (X^k) := by
  refine ⟨v.comp G * (C (k:K) * X) * derivative G, ?_⟩
  rw [mul_comp,mul_comp,comp_assoc,mul_comp,C_comp,X_comp,derivative_comp,derivative_X_pow]
  have e : X * X^(k-1) = (X:K[X])^k := by rw [←pow_succ', Nat.sub_add_cancel (by omega)]
  calc
    _ = v.comp (G.comp (X^k)) * (C (k:K) * (X * X^(k-1))) * (derivative G).comp (X^k) := by ring
    _ = _ := by rw [e]
end
end BonsaiTrunk

open Polynomial BonsaiTrunk

theorem bonsai_trunk_no_inner (P B : Polynomial (Polynomial ℝ))
    (d b a c : ℕ) (e f : Prop) (sp : is_bonsai_transform_signature P d e)
    (sb : is_bonsai_transform_signature B b f) (ha : 0 < a)
    (linear : P.coeff 1 ≠ 0 ∨ B.coeff 1 ≠ 0)
    (h u v : Polynomial (RatFunc ℝ))
    (hp : Polynomial.X^a * P.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) = u.comp h)
    (hb : Polynomial.X^c * B.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) =
      v.comp h * Polynomial.derivative h) : h.natDegree ≤ 1 := by
  by_contra! high
  obtain ⟨_,p0,p1,pz,_,pt,_⟩ := sp
  obtain ⟨_,b0,_,_,⟨r,br⟩,_⟩ := sb
  obtain ⟨H,h0,dl,dr,y,ny,hm⟩ := clearBoth (X^a * P) (X^c * B)
    (by simp [zero_pow ha.ne']) h u v high
    (by rw [Polynomial.map_mul,Polynomial.map_pow,map_X,hp])
    (by rw [Polynomial.map_mul,Polynomial.map_pow,map_X,hb])
  obtain ⟨k,z,nz,he⟩ := BonsaiTrunk.monomial P H a d p1 pz pt (avoid H B c r h0 br dr) dl
  obtain ⟨hk,G,hg⟩ := power h high H y ny hm k z nz he
  rcases linear with s | s
  · apply adjacent P p0 s a k hk (u.comp G)
    rw [hp,hg,comp_assoc]
  · obtain ⟨F,ef⟩ := weighted k hk G v
    apply adjacent B b0 s (c+1) k hk F
    rw [pow_succ',mul_assoc,hb,hg,ef]
