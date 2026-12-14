import AFTD.Prelude
import AFTD.Kb.Tcs.LuGcdHeight
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuDeterminantScreenTransfer
import AFTD.Kb.Tcs.LuGirthOfSieveRemainder
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuTwistedCharacterEstimates
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C

/-!
# lu_prime_fibre_gcd_count

Topic: graphs   Node: 43cc837e465d

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. From the quadratic root approach of the AFTD linear field bound to the exact distribution of prime prefix survivors. The characteristic two result in arXiv:2612.15984 and the half-word criterion in arXiv:2611.16470 do not give this count. Compare the determinant technique at https://ems.press/journals/rsmup/articles/13549914.

For a finite field F of odd order q, an extension E of degree j≥2, a nonzero D and r≤2(deg D+j)+1−n mod 2 (where only n is reduced modulo 2), sum the sizes of LUFlag.fibre over x of degree j. This equals the sum over roots Z mod X^(1−(n mod 2)) D of LUExact.tally. Write Q=q^j, Δ=X^(n mod 2)(X^n−4K), M=(1+Δ^floor(Q/2)) times the product of X^(q^i)−X for 0<i<j, and A=LUExact.full at Z. The tally is H(M tr A,M norm A)+H(M Δ norm A,0), with H(P,R)=Q−deg gcd(X^Q−X,P,R).
-/

namespace LUExact
open Polynomial Finset Classical LUCount LUMark LUPoly LUDet LUFlag LUCurve LUGap
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {K : F} {n j r : ℕ} {x y : E} {D Z : F[X]}

def delta (n : ℕ) (K : F) : F[X] := X^(n%2)*(X^n-C (4*K))

def mask (n j : ℕ) (K : F) : F[X] :=
  (∏ i ∈ Ico 1 j, (X^(Nat.card F^i)-X)) * (1+(delta n K)^((Nat.card F^j)/2))

def tally (n j r : ℕ) (K : F) (D Z : F[X]) : ℕ :=
  let A := full n j r K D Z
  let L := mask n j K
  ht j (L*A.trace) (L*A.norm) + ht j (L*delta n K*A.norm) 0

def atRoot (n j r : ℕ) (K : F) (D Z : F[X]) (x : E) : Finset E :=
  univ.filter fun y => x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K ∧
    passes j ((r+1)/2) (X^LUCount.c n*D) Z x y ∧
    passes j (r/2) D (X^(n%2)*Z) x (x^(n%2)*y)

lemma discr (x : E) (n : ℕ) (K : F) :
    aeval x (delta n K)= (x^(n%2)*x^(n/2))^2-4*x^(n%2)*algebraMap F E K := by
  simp only [delta,map_mul,map_pow,map_sub,aeval_X,aeval_C,map_ofNat]
  conv_lhs => arg 2; arg 1; rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
  ring

lemma split (h2 : (2:E)≠0) (hx : x≠0) :
    IsSquare (aeval x (delta n K)) ↔ ∃ y : E, x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K := by
  rw [discr]
  constructor
  · rintro ⟨z,hz⟩
    have d := pow_ne_zero (n%2) hx
    refine ⟨(x^(n%2)*x^(n/2)+z)/(2*x^(n%2)),?_⟩
    apply mul_left_cancel₀ (show 4*x^(n%2)≠0 by
      rw [show (4:E)=2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) d)
    field_simp
    linear_combination 4*hz
  · rintro ⟨y,hy⟩
    refine ⟨x^(n%2)*(y-(x^(n/2)-y)),?_⟩
    rw [←hy]
    ring

lemma mask_eq (h2 : (2:E)≠0) (he : Module.finrank F E=j)
    (hd : (minpoly F x).natDegree=j) (hx : x≠0) :
    aeval x (mask n j K) ≠ 0 ↔ ∃ y : E, x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K := by
  have q : Nat.card F^j=Fintype.card E := by
    rw [←he,←Module.natCard_eq_pow_finrank,Nat.card_eq_fintype_card]
  have valid : (∏ i ∈ Ico 1 j, (x^(Nat.card F^i)-x))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi h
    have v : minpoly F x ∣ (X^(Nat.card F^i)-X) :=
      minpoly.dvd F x (by rw [map_sub,map_pow,aeval_X,h])
    have a := (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=F) x)).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr v
    rw [hd] at a
    exact (not_le_of_gt (mem_Ico.mp hi).2) (Nat.le_of_dvd (mem_Ico.mp hi).1 a)
  rw [←split h2 hx,mask,map_mul,map_prod,map_add,map_one,map_pow]
  simp only [map_sub,map_pow,aeval_X]
  rw [mul_ne_zero_iff,iff_true_intro valid,true_and]
  rw [q,←quadraticChar_eq_pow_of_char_ne_two' (LUChi.oddChar h2)]
  by_cases u : aeval x (delta n K)=0
  · simp [u]
  rcases quadraticChar_dichotomy u with t|t
  · rw [t,iff_true_intro ((quadraticChar_one_iff_isSquare u).mp t)]
    simpa [one_add_one_eq_two] using h2
  · simp [t,quadraticChar_neg_one_iff_not_isSquare.mp t]

lemma lift (hy : x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K) :
    (x^(n%2)*y)^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*(x^(n%2)*y) := by
  rw [←hy,pow_add]
  ring

lemma dual (hy : x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K) :
    x^(n%2)*(x^(n/2)-y)*(x^(n/2)-(x^(n/2)-y))=algebraMap F E K := by
  rw [←hy]
  ring

lemma tn (hy : x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K) (A : Quad n K) :
    let a := ev x (x^(n%2)*y) (lift hy) A
    let b := ev x (x^(n%2)*(x^(n/2)-y)) (lift (dual hy)) A
    aeval x A.trace=a+b ∧ aeval x A.norm=a*b := by
  change aeval x A.trace=(aeval x A.re+aeval x A.im*(x^(n%2)*y))+
    (aeval x A.re+aeval x A.im*(x^(n%2)*(x^(n/2)-y))) ∧
    aeval x A.norm=(aeval x A.re+aeval x A.im*(x^(n%2)*y))*
    (aeval x A.re+aeval x A.im*(x^(n%2)*(x^(n/2)-y)))
  simp only [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def,map_add,map_mul,map_pow,
    map_ofNat,map_neg,map_sub,aeval_X,aeval_C,←hy,pow_add]
  constructor <;> ring

lemma pair_score (S : Finset E) {z a b : E} (sub : ∀ u ∈ S, u=y ∨ u=z)
    (h : y ∈ S ↔ a≠0) (h' : z ∈ S ↔ b≠0) :
    S.card = (if a+b≠0 ∨ a*b≠0 then 1 else 0) +
      (if y≠z ∧ a*b≠0 then 1 else 0) := by
  have some : (a+b≠0 ∨ a*b≠0) ↔ a≠0 ∨ b≠0 := by
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb]
  rw [if_congr some rfl rfl]
  simp only [mul_ne_zero_iff,←h,←h']
  by_cases hy : y∈S
  · by_cases hz : z∈S
    · have t : S={y,z} := by
        ext u
        simp only [mem_insert,mem_singleton]
        exact ⟨sub u,by rintro (rfl|rfl) <;> assumption⟩
      by_cases e : y=z
      · simp [hy,hz,e,t]
      · simp [hy,hz,e,t]
    · have t : S={y} := by
        ext u
        rw [mem_singleton]
        exact ⟨fun h => (sub u h).resolve_right (fun e => hz (e ▸ h)), fun e => e.symm ▸ hy⟩
      simp only [hy,hz,not_false_eq_true,or_true,true_or,and_false,if_true,if_false]
      simp [t]
  · by_cases hz : z∈S
    · have t : S={z} := by
        ext u
        rw [mem_singleton]
        exact ⟨fun h => (sub u h).resolve_left (fun e => hy (e ▸ h)), fun e => e.symm ▸ hz⟩
      simp only [hy,hz,not_false_eq_true,or_true,true_or,and_false,if_true,if_false,false_and]
      simp [t]
    · have t : S=∅ := eq_empty_of_forall_notMem fun u hu => (sub u hu).elim
        (fun e => hy (e ▸ hu)) (fun e => hz (e ▸ hu))
      simp [t]

lemma local_score (h2 : (2:E)≠0) (he : Module.finrank F E=j) (hj : 2≤j) (hd : D≠0)
    (hr : r ≤ 2*(D.natDegree+j)+LUCount.c n) (Z : F[X]) (x : E) :
    let A := full n j r K D Z
    let L := mask n j K
    (if (minpoly F x).natDegree=j then (atRoot n j r K D Z x).card else 0) =
      (if aeval x (L*A.trace)≠0 ∨ aeval x (L*A.norm)≠0 then 1 else 0) +
      (if aeval x (L*delta n K*A.norm)≠0 ∨ aeval x (0:F[X])≠0 then 1 else 0) := by
  dsimp only
  by_cases hx : (minpoly F x).natDegree=j
  · have nz : x≠0 := by
      intro z
      rw [z,minpoly.zero,natDegree_X] at hx
      omega
    by_cases pass : aeval x (mask n j K)≠0
    · obtain ⟨y,hy⟩ := (mask_eq h2 he hx nz).mp pass
      have good (u : E) (hu : x^(n%2)*u*(x^(n/2)-u)=algebraMap F E K) :
          u ∈ atRoot n j r K D Z x ↔ ev x (x^(n%2)*u) (lift hu) (full n j r K D Z) ≠ 0 := by
        rw [lu_cofactor_determinant_iff he (by omega) hd hr _ nz]
        simp only [atRoot,mem_filter,mem_univ,hu,true_and]
      have sub (u : E) (hu : u ∈ atRoot n j r K D Z x) : u=y ∨ u=x^(n/2)-y := by
        have hh := (mem_filter.mp hu).2.1
        have t : x^(n%2)*((u-y)*(u-(x^(n/2)-y)))=0 := by linear_combination hy-hh
        simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ nz)
      have del : aeval x (delta n K) ≠ 0 ↔ y≠x^(n/2)-y := by
        have t : aeval x (delta n K)=(x^(n%2)*(y-(x^(n/2)-y)))^2 := by
          rw [discr,←hy]
          ring
        rw [t]
        simp [nz,sub_eq_zero]
      obtain ⟨tr,nm⟩ := tn hy (full n j r K D Z)
      rw [if_pos hx,map_mul,map_mul,map_mul,map_mul,map_zero,tr,nm]
      simpa only [mul_ne_zero_iff,pass,true_and,del,ne_eq,not_true_eq_false,not_false_eq_true,or_false] using
        pair_score _ sub (good y hy) (good _ (dual hy))
    · have emp : atRoot n j r K D Z x=∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        exact pass ((mask_eq h2 he hx nz).mpr ⟨u,(mem_filter.mp hu).2.1⟩)
      simp [emp,not_not.mp pass]
  · have z : aeval x (mask n j K)=0 := by
      rw [mask,map_mul,map_prod]
      simp only [map_sub,map_pow,aeval_X]
      by_contra t
      exact hx (LUNorm.rank (left_ne_zero_of_mul t) he)
    simp [hx,z]

lemma fibre_sum (x : E) (n j r : ℕ) (K : F) (D : F[X]) :
    (fibre n j r K D x).card =
    ∑ Z ∈ solutions n K (X^LUCount.c n*D), (atRoot n j r K D Z x).card := by
  unfold fibre atRoot
  simp only [Finset.card_filter]
  rw [sum_product]

end
end LUExact

open Polynomial LUCount LUPoly LUFlag LUExact Finset Classical in
theorem lu_prime_fibre_gcd_count {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {j n r : ℕ} (h2 : (2:F)≠0) (he : Module.finrank F E=j)
    (hj : 2≤j) {D : F[X]} (hd : D≠0) (hr : r ≤ 2*(D.natDegree+j)+LUCount.c n) (K : F) :
    ∑ x ∈ (univ : Finset E) with (minpoly F x).natDegree=j, (fibre n j r K D x).card =
      ∑ Z ∈ solutions n K (X^LUCount.c n*D), tally n j r K D Z := by
  classical
  have h2' : (2:E) ≠ 0 := by
    rw [←map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  simp only [fibre_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  unfold tally
  dsimp only
  rw [lu_gcd_height he,lu_gcd_height he,←sum_add_distrib,sum_filter]
  exact sum_congr rfl fun x _ => local_score h2' he hj hd hr _ _
