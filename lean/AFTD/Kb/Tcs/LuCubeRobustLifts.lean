import AFTD.Prelude
import AFTD.Kb.Tcs.LuCubeWindowVariance
import AFTD.Kb.Tcs.LuPrimeSplitDiscrepancy
import AFTD.Kb.Tcs.LuMediumSplitProduct
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.V

/-!
# lu_cube_robust_lifts

Topic: graphs   Node: d0d8631477b6

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Controlling loss of the last compatible local choices at successive paired tests over a fixed field. Experiments 62948 and 62949.

Let q≥5, n,r,L natural, K a field element, T a finite set of monic primes each with two reduced solutions of H(n,K), P=∏T of degree d≥r, q^deg p≥4d for all p in T, R nonzero coprime to P, j positive with j≥2d. For each monic degree-j prime Q and each solution V mod RQ, count reduced solutions Y mod PRQ equal to V mod RQ and with top r slots in a set of at least L vectors. Let S consist of primes Q for which some such count differs from 2^|T| times the fraction of those vectors among q^r possibilities by more than one twelfth of that expectation. Then j |S| L 2^|T| ≤ 1152 q^(j−d+2r) ∏_{p∈T}(q^deg p+1).
-/

set_option maxHeartbeats 1200000

namespace LUCube
open Polynomial Finset Classical LUCount LUPoly LUWindow LUCover
noncomputable section
variable {F : Type} [Field F] [Fintype F] {P A B : F[X]} {n r : ℕ} {K : F}

open LUTransfer

def uniform (n r L : ℕ) (K : F) (P M : F[X]) : Prop :=
  ∀ V : F[X], M ∣ H n K V → ∀ S : Finset (Fin r → F), L ≤ S.card →
    let N := ((localRoots n K P M V).filter fun Y =>
      headVec (M.natDegree+P.natDegree) r Y ∈ S).card
    let J := S.card * (solutions n K P).card
    11*J ≤ 12*Nat.card F^r*N ∧ 12*Nat.card F^r*N ≤ 13*J

lemma bad_num {N W q s l : ℕ} {v : ℝ} (ls : l ≤ s)
    (bad : ¬(11*(s*W) ≤ 12*q*N ∧ 12*q*N ≤ 13*(s*W)))
    (b : ((q:ℝ)*N-s*W)^2 ≤ s*v) (nn : 0 ≤ v) :
    (l:ℝ)*W^2 ≤ 144*v := by
  rcases Nat.eq_zero_or_pos s with z|p
  · have e : l=0 := by omega
    rw [e,Nat.cast_zero,zero_mul]
    positivity
  have u : (s:ℝ)*W ≤ 12*((q:ℝ)*N-s*W) ∨ (s:ℝ)*W ≤ -12*((q:ℝ)*N-s*W) := by
    by_cases h : 11*(s*W) ≤ 12*q*N
    · have w : (13:ℝ)*(s*W) < 12*(q:ℝ)*N := by exact_mod_cast lt_of_not_ge (fun t => bad ⟨h,t⟩)
      left;linarith
    · have w : (12:ℝ)*(q:ℝ)*N < 11*(s*W) := by exact_mod_cast lt_of_not_ge h
      right;linarith
  have a : ((s:ℝ)*W)^2 ≤ 144*((q:ℝ)*N-s*W)^2 := by
    rcases u with u|u <;> have d := pow_le_pow_left₀ (by positivity) u 2 <;> linarith only [d]
  have h : (s:ℝ)*W^2 ≤ 144*v := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<s by positivity)
    linarith only [a,b]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ls) (sq_nonneg _)).trans h

lemma bad_cost {M U : F[X]} {L : ℕ} (hp : P.Monic) (m0 : M≠0)
    (hc : IsCoprime P M) (hi : P ∣ M*U-1)
    (bad : ¬ LUCube.uniform n r L K P M) :
    (L:ℝ)*rho n K P^2 ≤ 144*cost n r K P U := by
  unfold LUCube.uniform at bad
  obtain ⟨V,u⟩ := not_forall.mp bad
  obtain ⟨hv,u⟩ := Classical.not_imp.mp u
  obtain ⟨S,u⟩ := not_forall.mp u
  obtain ⟨ls,no⟩ := Classical.not_imp.mp u
  let f := headVec (F:=F) (M.natDegree+P.natDegree) r
  have h := in_bins (localRoots n K P M V) f S
  have e : (localRoots n K P M V).card = (solutions n K P).card := by
    obtain ⟨inj,onto⟩ := components hp.ne_zero m0 hc hv
    rw [←onto,card_image_of_injOn inj]
  rw [e,Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card (α:=F)] at h
  have z := h.trans (mul_le_mul_of_nonneg_left
    (LUWindow.reduce hp.ne_zero m0 hc hv hi r) (Nat.cast_nonneg _))
  refine bad_num ls no ?_ (LUWindow.positive ..)
  apply le_trans _ z
  apply le_of_eq
  unfold f
  congr 5
  exact (filter_congr_decidable _ _ _).symm

end
end LUCube

open Polynomial Finset Classical LUCount LUPoly LUMark LUCube in
theorem lu_cube_robust_lifts {F : Type} [Field F] [Fintype F] {n j r : ℕ} {K : F}
    (T : Finset F[X]) (hs : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2)
    (hq : 5 ≤ Nat.card F) (hj : 0<j) (L : ℕ) (R : F[X])
    (hR : R ≠ 0) (cp : IsCoprime (∏ p ∈ T, p) R)
    (hr : r ≤ (∏ p ∈ T, p).natDegree) (sp : 2*(∏ p ∈ T, p).natDegree ≤ j)
    (light : ∀ p ∈ T, 4*(∏ p ∈ T, p).natDegree ≤ Nat.card F^p.natDegree) :
    let P := ∏ p ∈ T, p
    let S := (primes F j).filter fun Q => ¬ LUCube.uniform n r L K P (R*Q)
    j * S.card * L * 2^T.card ≤
      1152 * Nat.card F^(j-P.natDegree+2*r) * ∏ p ∈ T, (Nat.card F^p.natDegree+1) := by
  intro P S
  change 2*P.natDegree ≤ j at sp
  have hp : P.Monic := monic_prod_of_monic T id (fun p h => (hs p h).1)
  have w : (solutions n K P).card = 2^T.card :=
    lu_medium_split_product_solutions_card_prod T (fun p h => (hs p h).1)
      (LUCube.pair T (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)) (fun p h => (hs p h).2.2)
  let inv := fun Q => if h : Q ∈ S then
    (LUWindow.pick hp (R*Q) (LUTransfer.prime_inv hp cp sp hj (mem_filter.mp h).1).1).choose else 0
  have hi : ∀ Q ∈ S, inv Q ∈ small F P.natDegree ∧ P ∣ R*Q*inv Q-1 := by
    intro Q h
    unfold inv
    rw [dif_pos h]
    exact (LUWindow.pick hp (R*Q) (LUTransfer.prime_inv hp cp sp hj (mem_filter.mp h).1).1).choose_spec
  have u : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P → 4*P.natDegree ≤ Nat.card F^p.natDegree := by
    intro p pm pi dv
    obtain ⟨q,hq,d⟩ := Prime.exists_mem_finset_dvd pi.prime dv
    have e : p=q := by_contra fun ne => sep ⟨pm,pi⟩ ⟨(hs q hq).1,(hs q hq).2.1⟩ ne d
    exact e.symm ▸ light q hq
  let f := LUTransfer.cost n r K P
  have c := LUWindow.pull (l:=j/4) (S:=S) hq hp (by omega : 2*(j/4)+P.natDegree ≤ j)
    u (fun Q h => (LUTransfer.prime_inv hp cp sp hj (mem_filter.mp h).1).2) inv hi f
    (fun _ => LUWindow.positive _ _)
  have d := c.trans (mul_le_mul_of_nonneg_left (lu_cube_window_variance T hs hr) (by positivity))
  have lo (Q : F[X]) (h : Q ∈ S) : (L:ℝ) * ((solutions n K P).card:ℝ)^2 ≤ 144*f (inv Q) := by
    obtain ⟨hq,bad⟩ := mem_filter.mp h
    exact bad_cost hp (mul_ne_zero hR (mem_primes.mp hq).1.ne_zero)
      (LUTransfer.prime_inv hp cp sp hj hq).1 (hi Q h).2 bad
  have b := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,←mul_sum] at b
  have l : (j:ℝ) ≤ 4*((↑(j/4:ℕ):ℝ)+1) := by exact_mod_cast (show j ≤ 4*(j/4+1) by omega)
  have a := mul_le_mul l b (by positivity) (by positivity)
  change _ ≤ 2*(Nat.card F:ℝ)^(j-P.natDegree) *
    ((Nat.card F:ℝ)^(2*r) * (solutions n K P).card * ∏ p ∈ T, ((Nat.card F:ℝ)^p.natDegree+1)) at d
  rw [w] at d
  rw [w,Nat.cast_pow,Nat.cast_ofNat] at a
  have fin : (j:ℝ) * S.card * L * 2^T.card ≤
      1152 * (Nat.card F:ℝ)^(j-P.natDegree+2*r) * ∏ p ∈ T, ((Nat.card F:ℝ)^p.natDegree+1) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^T.card by positivity)
    rw [pow_add]
    rw [Nat.cast_pow,Nat.cast_ofNat] at d
    linarith only [a,d]
  exact_mod_cast fin
