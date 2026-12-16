import AFTD.Prelude
import AFTD.Kb.Tcs.LuCubePairedRetention
import AFTD.Kb.Tcs.LuCubeRobustLifts
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuMediumSplitProduct
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuPrimeSplitDiscrepancy
import AFTD.Kb.Tcs.LuSplitLinearFirstPair
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuCubeFullCollisions
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C

/-!
# lu_many_paired_prime_runs

Topic: graphs   Node: b83ecc9c9e9c

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Paired split tests at fixed field size. AFTD experiments 62948, 62949.

Put h=⌊n/2⌋, c=1−n mod 2 (subtract the remainder). Over a finite field of odd order q≥5 choose K nonzero soluble at X^c. Let a≥2,t>0,2ta≤j, ta+j+c=h, r≤ta, 100n≤q^⌊a/2⌋ and 18432 q^(2r)≤(q−2)^r 2^t. There exist t distinct degree-a split primes. For every product P of t such primes there are at least q^j/(8j) split primes Q of degree j with the following property. Solutions V modulo X^c Q exist, and for every V the reduced lifts Y modulo X^c PQ passing the first i tests at both ends are nonempty for i≤r and strictly more than half survive each next paired test for i<r. The two numerators come from Y and its reduced complement X^h−X^c PQ−Y.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LUCube
open Polynomial Finset Classical LUCount LUPoly LUWindow LUCover
noncomputable section
variable {F : Type} [Field F] [Fintype F] {P A B : F[X]} {n r : ℕ} {K : F}

open LUMark
variable {a t j : ℕ}

lemma factor_loss {u : ℕ} (ht : 2*t ≤ u) (hu : 0 < u) :
    (u+1)^t ≤ 2*u^t := by
  have h : u*(u+1)^t ≤ (u+2*t)*u^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,pow_succ,←mul_assoc]
      apply (Nat.mul_le_mul_right (u+1) (ih (by omega))).trans
      have h := Nat.mul_le_mul_right (u^t) (show 2*t ≤ u by omega)
      linarith only [h]
  apply Nat.le_of_mul_le_mul_left _ hu
  exact h.trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))

lemma fraction {q b : ℕ} (hq : 5≤q) (sd : 2*(t*a)≤j) (ht : 2*t ≤ q^a)
    (room : 18432*q^(2*r) ≤ (q-2)^r * 2^t)
    (loss : j*b*(q-2)^r*2^t ≤ 1152*q^(j-t*a+2*r)*(q^a+1)^t) :
    8*j*b ≤ q^j := by
  have h := factor_loss ht (show 0<q^a by positivity)
  have eq : q^(j-t*a+2*r)*(q^a)^t = q^j*q^(2*r) := by
    rw [←pow_mul,←pow_add,←pow_add,mul_comm a t,show j-t*a+2*r+t*a=j+2*r by omega]
  have l := loss.trans (Nat.mul_le_mul_left _ h)
  have v := Nat.mul_le_mul_left (j*b) room
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2304*q^(2*r) by positivity)
  linarith only [l,v,eq]

def strong (n r : ℕ) (K : F) (P Q : F[X]) : Prop :=
  let M := X^(LUCount.c n)*Q
  let B := subst2 (LUCount.c n) (P*Q)
  let C := X^(n/2)-P*M
  (solutions n K M).Nonempty ∧
    ∀ V ∈ solutions n K M, ∀ i ≤ r,
      let N := survivors n K P M V B C (n%2)
      0 < N i ∧ (i < r → N i < 2*N (i+1))

lemma starts {M V C : F[X]} {e : ℕ}
    (hp : P≠0) (hm : M≠0) (hb : B≠0) (cp : IsCoprime P M) (hv : M ∣ H n K V) :
    survivors n K P M V B C e 0 = (solutions n K P).card := by
  obtain ⟨inj,onto⟩ := components hp hm cp hv
  have h : (localRoots n K P M V).card = (solutions n K P).card := by
    rw [←onto,card_image_of_injOn inj]
  unfold survivors
  rw [filter_true_of_mem, h]
  exact fun _ _ => ⟨LUAffine.initial hb _,LUAffine.initial hb _⟩

lemma good_prime {Q : F[X]} (hq : 5≤Nat.card F)
    (hp : P.Monic) (hQ : Q ∈ splitPrimes n K j) (hj : 2 ≤ j)
    (cp : IsCoprime P (X^(LUCount.c n))) (sp : 2*P.natDegree ≤ j)
    (len : P.natDegree+j+LUCount.c n=n/2)
    (x : ∃ Z : F[X], X^(LUCount.c n) ∣ H n K Z)
    (hw : (solutions n K P).card=2^t)
    (u : LUCube.uniform n r ((Nat.card F-2)^r) K P (X^(LUCount.c n)*Q))
    (hr : r ≤ P.natDegree) :
    strong n r K P Q := by
  obtain ⟨q,d⟩ := mem_filter.mp hQ
  obtain ⟨qm,_,qd⟩ := mem_primes.mp q
  let M := X^(LUCount.c n)*Q
  let B := subst2 (LUCount.c n) (P*Q)
  let C := X^(n/2)-P*M
  have mm : M.Monic := (monic_X_pow _).mul qm
  have md : M.natDegree=LUCount.c n+j := by
    rw [show M=X^(LUCount.c n)*Q from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) qm.ne_zero,
      natDegree_X_pow,qd]
  have eq : (P*M).degree = ↑(n/2) := by
    rw [degree_eq_natDegree (hp.mul mm).ne_zero,natDegree_mul hp.ne_zero mm.ne_zero,md]
    congr 1
    omega
  have hc : C.degree < ↑(M.natDegree+P.natDegree) := by
    have z := degree_sub_lt_left ((degree_X_pow (R:=F) (n/2)).trans eq.symm)
      (pow_ne_zero _ X_ne_zero) ((monic_X_pow _).leadingCoeff.trans (hp.mul mm).leadingCoeff.symm)
    rw [degree_X_pow] at z
    rw [show n/2=M.natDegree+P.natDegree by omega] at z
    unfold C
    rw [show n/2=M.natDegree+P.natDegree by omega]
    exact z
  have b0 : B ≠ 0 := subst2_ne _ (hp.mul qm).ne_zero
  have bd : B.natDegree+1=n%2+2*(M.natDegree+P.natDegree) := by
    rw [show B=subst2 (LUCount.c n) (P*Q) from rfl,subst2_deg _ (hp.mul qm).ne_zero,
      natDegree_mul hp.ne_zero qm.ne_zero,md,qd]
    unfold LUCount.c
    omega
  have pc : IsCoprime P M := (LUTransfer.prime_inv hp cp sp (by omega) q).1
  refine ⟨?_,?_⟩
  · have c : IsCoprime (X^(LUCount.c n)) Q := by
      simpa using LUFlag.coprime q hj (one_ne_zero : (1:F[X]) ≠ 0) (by simp;omega) (LUCount.c n)
    obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (solutions n K Q).card by omega)
    obtain ⟨Z,hz⟩ := x
    obtain ⟨V,hv,hh,_⟩ := crt (pow_ne_zero _ X_ne_zero) qm.ne_zero c hz ((mem_sol qm.ne_zero).mp hy).2
    exact ⟨V,(mem_sol mm.ne_zero).mpr ⟨hv,hh⟩⟩
  intro V hv i hi
  let N := survivors n K P M V B C (n%2)
  have s := ((mem_sol mm.ne_zero).mp hv).2
  have step (l : ℕ) (hl : l<r) : 0<N l → N l < 2*N (l+1) :=
    LUCube.keep hp.ne_zero mm.ne_zero hq u s b0 bd hc hl hr
  have init : N 0 = 2^t := (starts hp.ne_zero mm.ne_zero b0 pc s).trans hw
  have pos : 0<N i := by
    induction i with
    | zero => rw [init];positivity
    | succ i ih =>
      have h := step i hi (ih (by omega))
      omega
  exact ⟨pos,fun h => step _ h pos⟩

end
end LUCube

open Polynomial Finset Classical LUCount LUPoly LUCover LUCube in
theorem lu_many_paired_prime_runs {F : Type} [Field F] [Fintype F] {K : F} {n a t j r : ℕ}
    (h2 : (2:F)≠0) (hq : 5≤Nat.card F) (hk : K≠0)
    (x : ∃ Z : F[X], X^(LUCount.c n) ∣ H n K Z)
    (ha : 2≤a) (ht : 0<t) (sp : 2*(t*a)≤j) (len : t*a+j+LUCount.c n=n/2)
    (hr : r≤t*a) (field : 100*n≤Nat.card F^(a/2))
    (room : 18432*Nat.card F^(2*r) ≤ (Nat.card F-2)^r*2^t) :
    t ≤ (splitPrimes n K a).card ∧
    ∀ T ⊆ splitPrimes n K a, T.card=t →
      Nat.card F^j ≤ 8*j*((splitPrimes n K j).filter fun Q =>
        LUCube.strong n r K (∏ p ∈ T, p) Q).card := by
  have hda : a ≤ t*a := by simpa using Nat.mul_le_mul_right a ht
  have hdt : t ≤ t*a := by simpa using Nat.mul_le_mul_left t (show 1 ≤ a by omega)
  have f : 100*n ≤ Nat.card F^a := field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have hj : 2≤j := by omega
  have fp : 100*n ≤ Nat.card F^(j/2) :=
    field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  constructor
  · have h := f.trans (lu_split_prime_supply h2 hk ha (by omega) field)
    by_contra! l
    have k := Nat.mul_lt_mul_of_pos_left l (by omega : 0<4*a)
    rw [show 4*a*t=4*(t*a) by ring] at k
    omega
  intro T ht' hc
  let P := ∏ p ∈ T, p
  let R := (X:F[X])^(LUCount.c n)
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
  have cp : IsCoprime P R := by
    apply IsCoprime.prod_left
    intro p hp
    have q := LUFlag.coprime (mp p hp).1 ha (one_ne_zero : (1:F[X]) ≠ 0)
      (by rw [natDegree_one];omega) (LUCount.c n)
    simpa [R] using q.symm
  have w : (solutions n K P).card=2^t := (lu_medium_split_product_solutions_card_prod T hm
    (LUCube.pair T (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)) (fun p h => (hs p h).2.2)).trans (by rw [hc])
  let L := (Nat.card F-2)^r
  let S := (primes F j).filter fun Q => ¬ LUCube.uniform n r L K P (R*Q)
  have light (p) (hp : p ∈ T) : 4*P.natDegree ≤ Nat.card F^p.natDegree := by
    rw [(h p hp).2.2]; omega
  have hr' : r ≤ P.natDegree := by omega
  have sp' : 2*P.natDegree ≤ j := by omega
  have loss := lu_cube_robust_lifts T hs hq (show 0<j by omega) L R (pow_ne_zero _ X_ne_zero)
    cp hr' sp' light
  change j*S.card*L*2^T.card ≤
    1152*Nat.card F^(j-P.natDegree+2*r)*∏ p ∈ T, (Nat.card F^p.natDegree+1) at loss
  rw [prod_congr rfl (g:=fun _ => Nat.card F^a+1) (fun p hp => by rw [(h p hp).2.2]),
    prod_const,hc,pd] at loss
  have u := LUCube.fraction hq sp (show 2*t ≤ Nat.card F^a by omega) room loss
  let G := (splitPrimes n K j).filter fun Q => LUCube.strong n r K P Q
  have co : splitPrimes n K j ⊆ S ∪ G := by
    intro Q hQ
    by_cases e : LUCube.uniform n r L K P (R*Q)
    · exact mem_union_right _ (mem_filter.mpr ⟨hQ,
        LUCube.good_prime hq pm hQ hj cp sp' (by omega) x w e hr'⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hQ).1,e⟩)
  have total := (lu_split_prime_supply h2 hk hj (by omega) fp).trans
    (Nat.mul_le_mul_left _ ((card_le_card co).trans (card_union_le _ _)))
  change Nat.card F^j ≤ 8*j*G.card
  linarith only [u,total]
