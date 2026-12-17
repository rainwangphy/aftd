import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitDivisorRoot
import AFTD.Kb.Tcs.LuSplitLabelPad
import AFTD.Kb.Tcs.LuMonicHeadLabels
import AFTD.Kb.Tcs.LuCubeRobustLifts
import AFTD.Kb.Tcs.LuManyPairedPrimeRuns
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuCubeFullCollisions
import AFTD.Kb.Tcs.LuMediumSplitProduct
import AFTD.Kb.Tcs.V

/-!
# lu_two_raw_windows

Topic: graphs   Node: c6fa32e354a3

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Combining prescribed split prime products with lu_cube_robust_lifts.

For a finite field of odd order q≥5 suppose K is nonzero and a split linear place exists. Let a≥2, t>0, r≤ta, 2ta≤j, 100(a+1+r)≤N≤j≤n, d≥2050N, m=ta+d+j, 100n≤q^⌊a/2⌋ and 18432q^(3r)≤2^t. For any prescribed leading r coefficients after the monic term one can choose a single monic D of degree m with those coefficients so that the reduced roots of H(n,K) modulo D realize every window of r coefficients starting at degree m−r.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LUHeads
lemma thin {q a b j r t : ℕ} (hq : 5≤q) (sd : 2*(t*a)≤j) (ht : 2*t ≤ q^a)
    (room : 18432*q^(3*r) ≤ 2^t)
    (loss : j*b*2^t ≤ 1152*q^(j-t*a+2*r)*(q^a+1)^t) :
    8*j*q^r*b ≤ q^j := by
  have h := LUCube.factor_loss ht (show 0<q^a by positivity)
  have eq : q^(j-t*a+2*r)*(q^a)^t = q^j*q^(2*r) := by
    rw [←pow_mul,←pow_add,←pow_add,mul_comm a t,show j-t*a+2*r+t*a=j+2*r by omega]
  rw [show 3*r = r+2*r by omega,pow_add] at room
  have l := loss.trans (Nat.mul_le_mul_left _ h)
  have v := Nat.mul_le_mul_left (j*b) room
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2304*q^(2*r) by positivity)
  linarith only [l,v,eq]

open Polynomial Finset LUCount LUPoly LUWindow LUCover Classical
lemma raw {F : Type} [Field F] [Fintype F] {K : F} {n m r : ℕ} {P M : F[X]}
    (hp : P.Monic) (hm : M.Monic) (deg : (P*M).natDegree=m)
    (pos : 0 < (solutions n K P).card) (sol : (solutions n K M).Nonempty)
    (u : LUCube.uniform n r 1 K P M) :
    ∀ L ∈ small F m, ∃ Y ∈ solutions n K (P*M), (Y-L).degree < ↑(m-r) := by
  intro L hL
  obtain ⟨V,hv⟩ := sol
  have dim : M.natDegree+P.natDegree=m := by
    rw [natDegree_mul hp.ne_zero hm.ne_zero] at deg
    omega
  have e := (u V ((mem_sol hm.ne_zero).mp hv).2 {headVec m r L} (by simp)).1
  simp only [dim,card_singleton,one_mul,mem_singleton] at e
  have ne : ((localRoots n K P M V).filter fun Y => headVec m r Y = headVec m r L).Nonempty := by
    apply card_pos.mp
    by_contra! h
    have bad := Nat.eq_zero_of_le_zero h
    rw [bad,mul_zero] at e
    omega
  obtain ⟨Y,hy⟩ := ne
  obtain ⟨h,eq⟩ := mem_filter.mp hy
  have solY := (mem_filter.mp h).1
  have smallY := mem_small.mp (mem_filter.mp solY).1
  rw [deg] at smallY
  exact ⟨Y,solY,head_diff smallY (mem_small.mp hL) eq⟩
end LUHeads

open Polynomial Finset LUCount LUPoly LUCover in
theorem lu_two_raw_windows {F : Type} [Field F] [Fintype F] {K : F} {n a t N j d m r : ℕ}
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) (hk : K ≠ 0)
    (base : (splitPrimes n K 1).Nonempty)
    (ha : 2 ≤ a) (ht : 0 < t) (hr : r ≤ t*a) (sp : 2*(t*a) ≤ j)
    (hl : 100*(a+1+r) ≤ N) (hj : N ≤ j) (hn : j ≤ n)
    (hd : 2050*N ≤ d) (len : t*a+d+j=m)
    (field : 100*n ≤ Nat.card F^(a/2))
    (room : 18432*Nat.card F^(3*r) ≤ 2^t) :
    ∀ M ∈ mons F m, ∃ D ∈ mons F m, (D-M).degree < ↑(m-r) ∧
      ∀ L ∈ small F m, ∃ Y ∈ solutions n K D, (Y-L).degree < ↑(m-r) := by
  classical
  have hda : a ≤ t*a := by simpa using Nat.mul_le_mul_right a ht
  have hdt : t ≤ t*a := by simpa using Nat.mul_le_mul_left t (show 1 ≤ a by omega)
  have f : 100*n ≤ Nat.card F^a := field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have fp : 100*n ≤ Nat.card F^(j/2) :=
    field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have many : t ≤ (splitPrimes n K a).card := by
    have h := f.trans (lu_split_prime_supply h2 hk ha (by omega) field)
    by_contra! l
    have k := Nat.mul_lt_mul_of_pos_left l (by omega : 0<4*a)
    rw [show 4*a*t=4*(t*a) by ring] at k
    omega
  obtain ⟨T,ht',hc⟩ := Finset.exists_subset_card_eq many
  let P := ∏ p ∈ T, p
  have mp (p) (hp : p ∈ T) := mem_filter.mp (ht' hp)
  have h (p) (hp : p ∈ T) := mem_primes.mp (mp p hp).1
  have hs (p) (hp : p ∈ T) : p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 := by
    obtain ⟨mon,irr,_⟩ := h p hp
    have hi := (abs_le.mp (linear_le hk n ⟨mon,irr⟩)).2
    have top : (solutions n K p).card ≤ 2 := by
      unfold LUPoly.linear rho at hi
      exact_mod_cast (show ((solutions n K p).card:ℝ) ≤ 2 by linarith)
    exact ⟨mon,irr,le_antisymm top (mp p hp).2⟩
  have hm (p) (hp : p ∈ T) := (h p hp).1
  have pm : P.Monic := monic_prod_of_monic T id hm
  have pd : P.natDegree=t*a := by
    change (∏ p ∈ T,id p).natDegree=t*a
    rw [natDegree_prod_of_monic T id hm]
    simp only [id_eq]
    rw [sum_congr rfl (g:=fun _ => a) (fun p hp => (h p hp).2.2),sum_const,smul_eq_mul,hc]
  have w : (solutions n K P).card=2^t := (lu_medium_split_product_solutions_card_prod T hm
    (LUCube.pair T (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)) (fun p h => (hs p h).2.2)).trans (by rw [hc])
  obtain ⟨G,grp,fin,θ,card,one,mul,flat,head⟩ := lu_monic_head_labels F r
  let _ := Fintype.ofFinite G
  have odd : Odd (Nat.card G) := by
    rw [card,Nat.card_eq_fintype_card]
    refine Odd.pow (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two ?_))
    intro bad
    have e := ringChar.Nat.cast_ringChar (R:=F)
    rw [bad,Nat.cast_ofNat] at e
    exact h2 e
  let U := splitPrimes n K j
  let cell := fun g => U.filter (fun Q => θ Q=g)
  obtain ⟨g,_,best⟩ := exists_max_image (univ : Finset G) (fun u => (cell u).card) univ_nonempty
  have supply : Nat.card F^j ≤ 4*j*Nat.card F^r*(cell g).card := by
    have e := sum_le_sum (s:=univ) (fun u hu => best u hu)
    unfold cell at e
    rw [sum_card_fiberwise_eq_card_filter U univ θ,sum_const,smul_eq_mul,card_univ,
        ←Nat.card_eq_fintype_card,card,filter_true_of_mem (fun _ _ => mem_univ _)] at e
    rw [mul_assoc (4*j)]
    exact (lu_split_prime_supply h2 hk (by omega : 2≤j) hn fp).trans (Nat.mul_le_mul_left _ e)
  obtain ⟨B,hB⟩ := base
  intro M hM
  obtain ⟨R,hR,qR,factors⟩ := lu_split_label_pad odd h2 hq hk (by omega : 2≤a+1)
    hl (hj.trans hn) (field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))) hd hB
    θ one mul flat (θ M / (θ P * g))
  obtain ⟨rm,rd⟩ := mem_mons.mp hR
  have cp : IsCoprime P R := by
    apply IsCoprime.prod_left
    intro p hp
    apply (h p hp).2.1.coprime_iff_not_dvd.mpr
    intro dvd
    have dp := (h p hp).2.2
    rcases factors p (hm p hp) (h p hp).2.1 dvd with rfl | ⟨i,hi,hp'⟩
    · have := (mem_primes.mp (mem_filter.mp hB).1).2.2
      omega
    · have := (mem_primes.mp (mem_filter.mp hp').1).2.2
      have := (mem_Ico.mp hi).1
      omega
  let S := (primes F j).filter fun Q => ¬ LUCube.uniform n r 1 K P (R*Q)
  have light (p) (hp : p ∈ T) : 4*P.natDegree ≤ Nat.card F^p.natDegree := by
    rw [(h p hp).2.2]; omega
  have loss := lu_cube_robust_lifts T hs hq (show 0<j by omega) 1 R rm.ne_zero
    cp (by change r ≤ P.natDegree;omega) (by change 2*P.natDegree≤j;omega) light
  change j*S.card*1*2^T.card ≤
    1152*Nat.card F^(j-P.natDegree+2*r)*∏ p ∈ T, (Nat.card F^p.natDegree+1) at loss
  rw [mul_one,prod_congr rfl (g:=fun _ => Nat.card F^a+1) (fun p hp => by rw [(h p hp).2.2]),
    prod_const,hc,pd] at loss
  have cost := LUHeads.thin hq sp (show 2*t ≤ Nat.card F^a by omega) room loss
  have miss : ¬cell g ⊆ S := by
    intro sub
    have e := supply.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have pos : 0 < Nat.card F^j := by positivity
    linarith only [pos,e,cost]
  obtain ⟨Q,v,no⟩ := not_subset.mp miss
  obtain ⟨qmem,qg⟩ := mem_filter.mp v
  obtain ⟨qprime,qsol⟩ := mem_filter.mp qmem
  obtain ⟨qm,qi,qd⟩ := mem_primes.mp qprime
  have yes : LUCube.uniform n r 1 K P (R*Q) := by
    by_contra bad
    exact no (mem_filter.mpr ⟨qprime,bad⟩)
  have roots : (solutions n K (R*Q)).Nonempty := by
    apply lu_split_divisor_root hk (rm.mul qm)
    intro p mon irr dvd
    rcases irr.prime.dvd_or_dvd dvd with e|e
    · rcases factors p mon irr e with rfl|⟨i,_,hp⟩
      · exact (mem_filter.mp hB).2
      exact (mem_filter.mp hp).2
    rw [eq_of_monic_of_associated mon qm (irr.associated_of_dvd qi e)]
    exact qsol
  have deg : (P*(R*Q)).natDegree=m := by
    rw [natDegree_mul pm.ne_zero (rm.mul qm).ne_zero,natDegree_mul rm.ne_zero qm.ne_zero,
      pd,rd,qd,←Nat.add_assoc,len]
  have good := mem_mons.mpr ⟨pm.mul (rm.mul qm),deg⟩
  refine ⟨_,good,(head m (by omega) _ good _ hM).mp ?_,LUHeads.raw pm (rm.mul qm) deg
    (by rw [w]; positivity) roots yes⟩
  rw [mul _ _ pm (rm.mul qm),mul _ _ rm qm,qg,qR]
  rw [←mul_assoc,mul_comm (θ P),mul_assoc,div_mul_cancel]
