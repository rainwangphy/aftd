import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuLinearFraction
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.C

/-!
# lu_girth_factor_criterion

Topic: graphs   Node: fda89b3678aa

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare the half-word descriptions in arXiv:2611.16470 and https://mathdiscoveries.org/results/lazebnik-ustimenko (v5, Theorem 12 and Proposition 13).

Let F be any field in universe zero (F : Type 0, [Field F]), and let k,n be natural numbers with 2 ≤ k and k+4 = 2*n. The girth (SimpleGraph.girth) of lazebnik_ustimenko_lambda_graph F k is 2*n if and only if there exist polynomials A,B over F and a scalar K in F satisfying all of the following. K ≠ 0, degree(X^n−A) < n−1, degree(B) = n−1 (both degrees are Polynomial.degree in WithBot ℕ, comparing with the cast of n−1), A(−X) = (−1)^n A(X), B is monic, B(−X) = (−1)^(n+1) B(X), B divides A(X^n−A)−C(K) where A(X^n−A) denotes the product, and LUFrac.Straight n A B holds. The last condition requires n successive Euclidean quotients of the form aX with a nonzero, ending at a nonzero constant and zero.
-/

namespace LUFrac
open Polynomial
variable {F : Type} [Field F] {n : ℕ} {A B : F[X]}

theorem div_unique {Q R : F[X]} (hb : B ≠ 0)
    (he : A = B*Q+R) (hl : R.degree < B.degree) : A / B = Q ∧ A % B = R := by
  have hm : A % B = R := by
    have hd : B ∣ A-R := by rw [he,add_sub_cancel_right]; exact dvd_mul_right _ _
    rw [mod_eq_of_dvd_sub hd,(mod_eq_self_iff hb).mpr hl]
  refine ⟨?_,hm⟩
  apply mul_left_cancel₀ hb
  have hv := EuclideanDomain.div_add_mod A B
  rw [hm] at hv
  linear_combination hv + he

theorem Straight.scale (h : Straight n A B) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    Straight n (C a*A) (C b*B) := by
  induction n generalizing A B a b with
  | zero =>
    obtain ⟨rfl,z,hz,rfl⟩ := h
    exact ⟨mul_zero _,a*z,mul_ne_zero ha hz,(map_mul _ _ _).symm⟩
  | succ n ih =>
    obtain ⟨hne,⟨c,hc,he⟩,hn⟩ := h
    have hne' := mul_ne_zero (C_ne_zero.mpr hb) hne
    have hh : C b * C (a*c/b) = C a * C c := by
      rw [← map_mul,mul_div_cancel₀ _ hb,map_mul]
    have ht : C a*A = C b * B * (C (a*c/b) * X) + C a*(A%B) := by
      have hv := EuclideanDomain.div_add_mod A B
      rw [he] at hv
      linear_combination -C a * hv - B * X * hh
    have hlt : (C a*(A%B)).degree < (C b * B).degree := by
      rw [degree_C_mul ha,degree_C_mul hb]
      exact EuclideanDomain.mod_lt _ hne
    obtain ⟨hd,hm⟩ := div_unique hne' ht hlt
    rw [Straight,hm]
    exact ⟨hne',⟨_,div_ne_zero (mul_ne_zero ha hc) hb,hd⟩,ih hn b a hb ha⟩

theorem Straight.parity (h : Straight n A B) :
    A.comp (-X) = (-1:F[X])^n * A ∧ B.comp (-X) = (-1:F[X])^(n+1) * B := by
  induction n generalizing A B with
  | zero =>
    obtain ⟨rfl,z,_,rfl⟩ := h
    simp
  | succ n ih =>
    obtain ⟨_,⟨c,_,he⟩,hn⟩ := h
    obtain ⟨hb,hr⟩ := ih hn
    have hv := EuclideanDomain.div_add_mod A B
    rw [he] at hv
    have hh := congrArg (fun P : F[X] => P.comp (-X)) hv
    simp only [add_comp,mul_comp,C_comp,X_comp,hb,hr,pow_succ] at hh ⊢
    constructor
    · linear_combination -hh - (-1:F[X])^n * hv
    · ring
end LUFrac

namespace LUFrac
open Polynomial
variable {F : Type} [Field F]

theorem cancel_factor {A B D E P : F[X]} {K : F} (hK : K ≠ 0)
    (h : A*D-C K=B*E) (hs : B ∣ A*P-C K) (hl : (P-D).degree < B.degree) : P = D := by
  obtain ⟨q,hq⟩ := hs
  have hdiv : B ∣ P-D := by
    rw [← ((isUnit_iff_ne_zero.mpr hK).map (C : F →+* F[X])).dvd_mul_left]
    refine ⟨q*D-E*P,?_⟩
    linear_combination D*hq-P*h
  by_contra he
  exact not_le.mpr hl (degree_le_of_dvd hdiv (sub_ne_zero.mpr he))

theorem product_eq (w : List F) (z d : F) :
    (C z * lu_transfer w 0 0) * (C d * (C z * lu_transfer w 1 1)) -
      C (d * ((-1:F)^w.length * z^2)) =
      (C z * lu_transfer w 1 0) * (C d * (C z * lu_transfer w 0 1)) := by
  have h := lu_transfer_det w
  rw [Matrix.det_fin_two] at h
  simp only [map_mul,map_pow,map_neg,map_one]
  linear_combination C d * C z ^ 2 * h

theorem smallD (w : List F) (h : w ≠ []) (z d : F) :
    (C d * (C z * lu_transfer w 1 1)).degree < ↑(w.length-1) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [coeff_C_mul,coeff_C_mul,small11 w h i (by omega),mul_zero,mul_zero]

end LUFrac

open Polynomial in
theorem lu_girth_factor_criterion (F : Type) [Field F] (k n : ℕ) (hk : 2 ≤ k)
    (hkn : k+4 = 2*n) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*n ↔
    ∃ (A B : F[X]) (K : F), K ≠ 0 ∧ (X^n-A).degree < ↑(n-1) ∧ B.degree = ↑(n-1) ∧
      A.comp (-X) = (-1:F[X])^n * A ∧ B.Monic ∧
      B.comp (-X) = (-1:F[X])^(n+1) * B ∧ B ∣ A*(X^n-A) - C K ∧ LUFrac.Straight n A B := by
  constructor
  · intro hg
    obtain ⟨w,d,hw,h0,hd,he⟩ := lu_cycle_half_trace hk hkn hg
    have hp : w.prod ≠ 0 := List.prod_ne_zero (fun h => h0 0 h rfl)
    let z := w.prod⁻¹
    have hz : z ≠ 0 := inv_ne_zero hp
    have hn : w ≠ [] := by intro e; simp [e] at hw; omega
    have hi : C z * C w.prod = (1:F[X]) := by rw [← map_mul,inv_mul_cancel₀ hp,map_one]
    have hh : X^n-C z*lu_transfer w 0 0 = C d * (C z * lu_transfer w 1 1) := by
      linear_combination -C z * he - X^n * hi
    let B := C z * lu_transfer w 1 0
    have hs : LUFrac.Straight n (C z * lu_transfer w 0 0) B :=
      (lu_linear_fraction ..).mpr ⟨w,z,hw,h0,hz,rfl,rfl⟩
    have hb : B.degree = ↑(n-1) := by rw [← hw];exact LUFrac.size_second w h0 hn z hz
    have hb' : B ≠ 0 := by intro e; simp [e] at hb
    have hu := inv_ne_zero (leadingCoeff_ne_zero.mpr hb')
    have hs' := hs.scale 1 _ one_ne_zero hu
    rw [map_one,one_mul] at hs'
    refine ⟨_,_,d*((-1:F)^w.length*z^2),mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ (by simp))
      (pow_ne_zero _ hz)),?_,?_,hs'.parity.1,?_,hs'.parity.2,?_,hs'⟩
    · rw [hh,← hw]
      exact LUFrac.smallD w hn z d
    · rw [degree_C_mul hu,hb]
    · rw [mul_comm]
      exact monic_mul_leadingCoeff_inv hb'
    · rw [hh]
      apply dvd_trans _ (show B ∣ _ from ⟨_,LUFrac.product_eq w z d⟩)
      refine ⟨C B.leadingCoeff,?_⟩
      rw [mul_comm _ B,mul_assoc,← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hb'),map_one,mul_one]
  · rintro ⟨A,B,K,hK,hA,hB,_,_,_,hdiv,hs⟩
    obtain ⟨w,z,hw,h0,hz,rfl,rfl⟩ := (lu_linear_fraction ..).mp hs
    let d := K / ((-1:F)^w.length * z^2)
    have hu : (-1:F)^w.length * z^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hz)
    have hd : d ≠ 0 := div_ne_zero hK hu
    have hd' := LUFrac.product_eq w z d
    rw [div_mul_cancel₀ _ hu] at hd'
    have hn : w ≠ [] := by intro e; simp [e] at hw; omega
    have he := LUFrac.cancel_factor hK hd' hdiv (by
      rw [hB]
      apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt hA _)
      rw [← hw]
      exact LUFrac.smallD w hn z d)
    rw [← hw] at hkn he ⊢
    apply lu_trace_girth w d hd h0 _ k hk (.inl hkn)
    refine ⟨C z⁻¹,?_⟩
    have hi : C z⁻¹*C z = (1:F[X]) := by rw [← map_mul,inv_mul_cancel₀ hz,map_one]
    linear_combination -C z⁻¹ * he - (lu_transfer w 0 0 + C d * lu_transfer w 1 1)*hi
