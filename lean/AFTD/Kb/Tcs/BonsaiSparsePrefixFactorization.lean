import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_sparse_prefix_factorization

Topic: combinatorics   Node: a7ad30126528

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69852 and 69910. Extends the coprime splitting in the single stretch proof to sparse lower factors.

For polynomials in Y over the integer polynomials in X, suppose p,q are monic of Y degree at least m, each supported on at most K exponents of Y and each specializing at X=1 to (Y−1)^L times Y^m. Suppose u and v have Y degrees at most w and specialize at X=1 to polynomials nonzero at both zero and one. If the natural degree of up−vq plus 2Kw+1 is at most m, then u=v.
-/

namespace BonsaiScale
open Polynomial Finset BonsaiLeaf
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000

local notation "red" => BonsaiChain.collapse
variable {p q u v : Plane} {L D K m n t w : ℕ}

lemma hole (S : Finset ℕ) (w b : ℕ) :
    ∃ t, b ≤ t ∧ t ≤ b+w*S.card ∧ ∀ i ∈ S, t ≤ i → t+w ≤ i := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, b ≤ i → b+w ≤ i
    · exact ⟨b,le_rfl,by omega,h⟩
    push Not at h
    obtain ⟨j,hj,a,c⟩ := h
    obtain ⟨t,lo,hi,r⟩ := ih _ (erase_ssubset hj) (b+w)
    refine ⟨t,by omega,?_,fun i h g => r i (mem_erase.mpr ⟨by omega,h⟩) g⟩
    rw [←card_erase_add_one hj,mul_add,mul_one]
    omega

lemma bound {a k : ℕ} (h : Sparse a k D p) : p.support.card ≤ 2^a := by
  induction h with
  | atom i j =>
    exact (card_le_card (support_C_mul_X_pow_subset _ _)).trans (by simp)
  | add h g a b =>
    exact (card_le_card support_add).trans ((card_union_le _ _).trans
      ((Nat.add_le_add a b).trans (by rw [pow_succ,mul_two])))
  | sub h g a b =>
    rw [sub_eq_add_neg]
    apply (card_le_card support_add).trans
    rw [support_neg]
    exact (card_union_le _ _).trans ((Nat.add_le_add a b).trans (by rw [pow_succ,mul_two]))
  | relax h u t => exact t.trans (Nat.pow_le_pow_right (by decide) u)

lemma noLow {R : Type} [CommRing R] [IsDomain R] {f : R[X]} {s : ℕ}
    (d : f.natDegree < s) (v : X^s ∣ f) : f=0 := by
  by_contra ne
  have := natDegree_le_of_dvd v ne
  rw [natDegree_X_pow] at this
  omega

lemma cut (hp : p.Monic) (a : t ≤ p.natDegree) (b : 0 < t)
    (h : ∀ i ∈ p.support, t ≤ i → t+w ≤ i)
    (c : X^t ∣ red p) :
    ∃ P : Plane, P.Monic ∧ X^(t+w) ∣ P ∧ (p-P).natDegree < t ∧ red P = red p := by
  let l := p %ₘ X^t
  have e : l.natDegree < t := by
    by_cases he : l = 0
    · rwa [he,natDegree_zero]
    have f := natDegree_lt_natDegree he (degree_modByMonic_lt p (monic_X_pow t))
    rwa [natDegree_X_pow] at f
  have k : X^t ∣ p-l := ⟨p /ₘ X^t,by unfold l; rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]⟩
  refine ⟨p-l,hp.sub_of_left (degree_lt_degree (e.trans_le a)),?_,by rwa [sub_sub_cancel],?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases f : i < t
    · exact X_pow_dvd_iff.mp k i f
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (e.trans_le (by omega)),
      sub_zero,←notMem_support_iff]
    exact fun u => hi.not_ge (h i u (by omega))
  · have hq := map_dvd red k
    rw [map_pow,map_sub] at hq
    have m : red X = X := by simp [BonsaiChain.collapse]
    rw [m] at hq
    have dv : X^t ∣ red l := by simpa using dvd_sub c hq
    have g : (red l).natDegree < t := natDegree_map_le.trans_lt e
    rw [map_sub,noLow g dv,sub_zero]

lemma relative (hp : p.Monic) (hc : red p = (X-1)^L * X^m)
    (a : (red u).eval 0 ≠ 0) (b : (red u).eval 1 ≠ 0) :
    IsRelPrime p u := by
  have relAt (x : ℤ) (h : (red u).eval x ≠ 0) : IsRelPrime (X-C x) (red u) := by
    apply (irreducible_X_sub_C _).isRelPrime_iff_not_dvd.mpr
    rintro ⟨f,e⟩
    apply h
    rw [e,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  have z : IsRelPrime (red p) (red u) := by
    rw [hc]
    apply IsRelPrime.mul_left
    · apply IsRelPrime.pow_left
      simpa using relAt 1 b
    · apply IsRelPrime.pow_left
      simpa using relAt 0 a
  intro f g k
  apply isUnit_of_isUnit_leadingCoeff_of_isUnit_map (evalRingHom (1:ℤ))
    (hp.isUnit_leadingCoeff_of_dvd g)
  exact z (map_dvd red g) (map_dvd red k)

lemma extract (hp : p.Monic) (hq : q.Monic)
    (ap : red p = (X-1)^L * X^m) (aq : red q = (X-1)^L * X^m)
    (a : (red u).eval 0 ≠ 0) (b : (red u).eval 1 ≠ 0)
    (c : (red v).eval 0 ≠ 0) (d : (red v).eval 1 ≠ 0)
    (h : u*p=v*q) : u=v := by
  have g : p ∣ q := by
    apply (relative hp ap c d).dvd_of_dvd_mul_left
    rw [←h]
    exact dvd_mul_left _ _
  have k : q ∣ p := by
    apply (relative hq aq a b).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_left _ _
  have e := eq_of_monic_of_associated hp hq (associated_of_dvd_dvd g k)
  rw [e] at h
  exact mul_right_cancel₀ hq.ne_zero h

lemma recover (hp : p.Monic) (hq : q.Monic)
    (ap : red p = (X-1)^L * X^m) (aq : red q = (X-1)^L * X^m)
    (a : (red u).eval 0 ≠ 0) (b : (red u).eval 1 ≠ 0)
    (c : (red v).eval 0 ≠ 0) (d : (red v).eval 1 ≠ 0)
    (s : p.support.card ≤ K) (r : q.support.card ≤ K)
    (e : u.natDegree ≤ w) (f : v.natDegree ≤ w)
    (i : m ≤ p.natDegree) (j : m ≤ q.natDegree)
    (h : (u*p-v*q).natDegree+w*(K+K)+1 ≤ m) : u=v := by
  obtain ⟨t,lo,hi,g⟩ := hole (p.support ∪ q.support) w ((u*p-v*q).natDegree+1)
  have ll := Nat.mul_le_mul_left w ((card_union_le p.support q.support).trans (Nat.add_le_add s r))
  have tm : t ≤ m := by omega
  have dv : X^t ∣ (X-1:Base)^L * X^m := dvd_mul_of_dvd_right (pow_dvd_pow X tm) _
  obtain ⟨P,ma,da,ga,ca⟩ := cut hp (tm.trans i) (by omega)
    (fun k hk => g k (mem_union_left _ hk)) (ap.symm ▸ dv)
  obtain ⟨Q,mb,db,gb,cb⟩ := cut hq (tm.trans j) (by omega)
    (fun k hk => g k (mem_union_right _ hk)) (aq.symm ▸ dv)
  apply extract ma mb (ca.trans ap) (cb.trans aq) a b c d
  apply sub_eq_zero.mp
  apply noLow _ (dvd_sub (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _))
  have ta : (u * (p-P)).natDegree < t+w := natDegree_mul_le.trans_lt (by omega)
  have tb : (v * (q-Q)).natDegree < t+w := natDegree_mul_le.trans_lt (by omega)
  rw [show u*P-v*Q=u*p-v*q-(u*(p-P)-v*(q-Q)) by ring]
  exact (natDegree_sub_le _ _).trans_lt
    (max_lt (by omega) ((natDegree_sub_le _ _).trans_lt (max_lt ta tb)))

end
end BonsaiScale

open Polynomial in
theorem bonsai_sparse_prefix_factorization
    {p q u v : Polynomial (Polynomial ℤ)} {L m K w : ℕ}
    (hp : p.Monic) (hq : q.Monic)
    (ap : BonsaiChain.collapse p = (X-1)^L * X^m)
    (aq : BonsaiChain.collapse q = (X-1)^L * X^m)
    (a : (BonsaiChain.collapse u).eval 0 ≠ 0) (b : (BonsaiChain.collapse u).eval 1 ≠ 0)
    (c : (BonsaiChain.collapse v).eval 0 ≠ 0) (d : (BonsaiChain.collapse v).eval 1 ≠ 0)
    (s : p.support.card ≤ K) (r : q.support.card ≤ K)
    (e : u.natDegree ≤ w) (f : v.natDegree ≤ w)
    (i : m ≤ p.natDegree) (j : m ≤ q.natDegree)
    (h : (u*p-v*q).natDegree+w*(K+K)+1 ≤ m) : u=v := by
  exact BonsaiScale.recover hp hq ap aq a b c d s r e f i j h
