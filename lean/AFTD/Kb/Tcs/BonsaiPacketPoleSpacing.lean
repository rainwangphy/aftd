import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPrimeForestInjective
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_packet_pole_spacing

Topic: combinatorics   Node: 4e0d84cdd97f

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386. Terminal swap test in experiments 69735 and 69775. The inner variable X marks missed vertices and Y is the outer variable.

Suppose the unweighted sample forms of two equal-size forests differ by (Y−X)W with W nonzero. For every prime p there is a coefficient of W in Y with two nonzero terms whose exponents in X differ modulo p.
-/

namespace BonsaiPrime
open Polynomial Finset

lemma residue {S : Type} [CommRing S] {w : S} {p : ℕ} (hw : w^p = 1)
    (P : ℤ[X]) (hp : P.eval 1 = 0)
    (h : ∀ i ∈ P.support, ∀ j ∈ P.support, i % p = j % p) :
    P.eval₂ (Int.castRingHom S) w = 0 := by
  rcases P.support.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [support_eq_empty.mp e,eval₂_zero]
  have t : ∑ i ∈ P.support, P.coeff i = 0 := by
    simpa [eval_eq_sum,Polynomial.sum] using hp
  rw [eval₂_eq_sum,Polynomial.sum]
  calc
    _ = ∑ i ∈ P.support, (Int.castRingHom S) (P.coeff i) * w^(a%p) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_eq_pow_mod i hw,h i hi a ha]
    _ = 0 := by rw [←Finset.sum_mul,←map_sum,t,map_zero,zero_mul]
end BonsaiPrime

open Polynomial in
theorem bonsai_packet_pole_spacing
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ)) (nz : W ≠ 0)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (p : ℕ) (hp : p.Prime) :
    ∃ i j k : ℕ, j ∈ (W.coeff i).support ∧ k ∈ (W.coeff i).support ∧ j % p ≠ k % p := by
  have c := congrArg BonsaiChain.collapse fac
  rw [map_sub,map_mul,BonsaiChain.lowForm,BonsaiChain.lowForm,size,sub_self] at c
  have h : BonsaiChain.collapse (X - C X) ≠ 0 := by
    simp only [BonsaiChain.collapse,coe_mapRingHom,Polynomial.map_sub,map_X,map_C]
    exact X_sub_C_ne_zero _
  have cw := (mul_eq_zero.mp c).resolve_left h
  let : Fact p.Prime := ⟨hp⟩
  let K := CyclotomicField p ℚ
  have cy (F : Type) [Field F] [CharZero F] :
      IsCyclotomicExtension {p} F (CyclotomicField p F) := inferInstance
  have : IsCyclotomicExtension {p} ℚ K := by
    convert! cy ℚ using 1
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have pw : hζ.toInteger ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  let φ := eval₂RingHom (Int.castRingHom _) hζ.toInteger
  by_contra! bad
  have wz : W.map φ = 0 := by
    apply Polynomial.ext
    intro i
    rw [coeff_map,coeff_zero]
    have e := congrArg (fun f : ℤ[X] => f.coeff i) cw
    change (Polynomial.map (evalRingHom (1:ℤ)) W).coeff i = (0:ℤ[X]).coeff i at e
    rw [coeff_map,coeff_zero] at e
    exact BonsaiPrime.residue pw _ e (fun j hj k hk => bad i j k hj hk)
  have f := congrArg (Polynomial.map φ) fac
  rw [Polynomial.map_mul,wz,mul_zero,Polynomial.map_sub] at f
  have v := BonsaiPrime.recover hζ.zeta_sub_one_prime' ha hb (sub_eq_zero.mp f.symm)
  rw [v,sub_self] at fac
  exact nz ((mul_eq_zero.mp fac).resolve_left (X_sub_C_ne_zero _))
