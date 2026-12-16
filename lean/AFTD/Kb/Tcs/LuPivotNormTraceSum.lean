import AFTD.Prelude
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuFullDegreePrimeSum
import AFTD.Kb.Tcs.LuGirthOfTraceLoss
import AFTD.Kb.Tcs.LuTraceDegreeFilter
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuGirthOfTracePair
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# lu_pivot_norm_trace_sum

Topic: graphs   Node: 58995c5d5008

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Paired split tests at fixed field size. AFTD experiments 62976, 62978.

For the prime family of lu_girth_of_trace_loss, at each r<⌊(n−2)/2⌋ the cardinality of the incoming paired population equals m times the sum of the norm record counts over degree-m primes Q and admissible z at zero. The identical formula with the leading coefficient restricted to zero counts the next forward losses. Here m=⌊(n−1)/2⌋.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LUPivotNorm
open Polynomial Finset Classical LUCount LUPoly LUMark LUMoment LUHeads LUCurve LUGap
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
  {m n s b r : ℕ} {K z : F} {x y w u : E} {U : F[X]}

lemma dual_unique (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    {v : E} (h : Dual F m x w) (k : Dual F m x v) : w=v := by
  by_contra ne
  obtain ⟨z,hz⟩ := Algebra.trace_surjective F E 1
  obtain ⟨f,hf,ev⟩ := LUMoment.rep he hd (z/(w-v))
  have eq := (h f hf).trans (k f hf).symm
  rw [←sub_eq_zero,←map_sub,←sub_mul,ev,mul_div_cancel₀ _ (sub_ne_zero.mpr ne),hz] at eq
  exact one_ne_zero eq

lemma block (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    (hx : x≠0) (h : Dual F m x w) (hb : 2*b≤ m+1) (s : ℕ)
    (hu : aeval x U=u) :
    splitTest (minpoly F x) (X^s*U) b ↔
      ∀ i ≤ b, (hankel (moment F x w u) s i).det ≠ 0 := by
  -- A short pair is exactly a null vector for one of the leading minors.
  constructor
  · intro t i hi e
    obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    obtain ⟨f,hf,p⟩ := (LUMoment.kernel he hd h (by omega : i≤ m) u s v).mp hv'
    have d : minpoly F x ∣ f-X^s*U*LUExact.code v := by
      apply minpoly.dvd
      rw [map_sub,map_mul,map_mul,map_pow,aeval_X,hu,p,sub_self]
    have a := (t.2 _ _ (show m-i+i=(minpoly F x).natDegree by omega) hi _ _ hf
      (LUExact.low_code v) d).2
    exact hv (funext (LUExact.code_zero a))
  · intro t
    refine ⟨by omega,?_⟩
    intro a i eq hi f g hf hg d
    have l : a=m-i := by omega
    subst a
    let v : Fin i → F := fun j => g.coeff j
    have ev : LUExact.code v=g := LUExact.code_inv hg
    have w' := minpoly.dvd_iff.mp d
    rw [map_sub,map_mul,map_mul,map_pow,aeval_X,hu,sub_eq_zero] at w'
    have k := (LUMoment.kernel he hd h (by omega : i≤ m) u s v).mpr ⟨f,hf,by rw [ev];exact w'⟩
    have v0 : v=0 := Matrix.mulVec_injective_of_det_ne_zero (t i hi)
      (k.trans (Matrix.mulVec_zero _).symm)
    have gz : g=0 := by rw [←ev,v0];simp [LUExact.code]
    rw [gz,mul_zero,sub_zero] at d
    have nz := (minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)).ne_zero
    exact ⟨LUHeads.from_low (hf.mono (show m-i≤ m by omega))
      ((degree_eq_natDegree nz).trans (by rw [hd])) d,gz⟩

lemma regular_iff (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    (hx : x≠0) (h : Dual F m x w) (hr : r≤ m)
    (hu : aeval x U=u) :
    history r (minpoly F x) U ↔ regular (moment F x w u) r := by
  have a := block he hd hx h (show 2*((r+1)/2)≤ m+1 by omega) 0 hu
  have b := block he hd hx h (show 2*(r/2)≤ m+1 by omega) 1 hu
  rw [pow_zero,one_mul] at a
  rw [pow_one] at b
  exact and_congr a b

lemma lost_iff (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    (hx : x≠0) (h : Dual F m x w) (hr : r< m)
    (hu : aeval x U=u) (prev : history r (minpoly F x) U) :
    ¬splitTest (minpoly F x) (X^(r%2)*U) (r/2+1) ↔
      nextMinor (moment F x w u) r = 0 := by
  have a := (block he hd hx h (show 2*(r/2)≤ m+1 by omega) (r%2) hu).mp (LUPivotNorm.shift prev)
  rw [block he hd hx h (show 2*(r/2+1)≤ m+1 by omega) (r%2) hu]
  constructor
  · intro no
    by_contra ne
    apply no
    intro i hi
    rcases lt_or_eq_of_le hi with t|t
    · exact a _ (by omega)
    · subst i;exact ne
  · exact fun e g => g _ le_rfl e

def collection (n r : ℕ) (K : F) (E : Type) [Field E] [Fintype E] [Algebra F E] (loss : Bool) :=
  if loss then LUMoment.lost n r K E else LUMoment.both n r K E

lemma entry (loss : Bool) (v : Point F E) :
    v ∈ collection n r K E loss ↔ admissible n K v ∧ regular (sequenceAt n v) r ∧
      regular (sequenceAt n (opposite n v)) r ∧
        (loss=true → nextMinor (sequenceAt n v) r=0) := by
  cases loss <;> simp [collection,LUMoment.lost,LUMoment.both,and_assoc]

lemma eligible (hn : 5≤n) (he : Module.finrank F E=compressedWidth n) (hr : r<(n-2)/2)
    (hd : (minpoly F x).natDegree=compressedWidth n)
    (hw : Dual F (compressedWidth n) x w) (hz : origin n K z)
    (loss : Bool) (smallU : U ∈ small F (compressedWidth n)) :
    U ∈ pool n r K z (minpoly F x) loss ↔
      (x,w,algebraMap F E z+x^LUCount.c n*aeval x U,z) ∈ collection n r K E loss := by
  let m := compressedWidth n
  let y := algebraMap F E z+x^LUCount.c n*aeval x U
  have hc : n/2=m+LUCount.c n := by unfold m compressedWidth LUCount.c;omega
  have rm : r< m := by unfold m compressedWidth LUCount.c;omega
  have hx : x≠0 := by
    intro eq
    rw [eq,minpoly.zero,natDegree_X] at hd
    unfold compressedWidth LUCount.c at hd
    omega
  have hu : sample n x y z = aeval x U := by
    unfold y
    rw [sample,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
  have hv : sample n x (x^(n/2)-y) (-z) = aeval x (X^m-U) := by
    rw [sample,map_neg,div_eq_iff (pow_ne_zero _ hx),map_sub,map_pow,aeval_X,hc,pow_add]
    unfold y
    ring
  have eq : minpoly F x ∣ H n K (C z+X^LUCount.c n*U) ↔
      x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K := by
    simp only [minpoly.dvd_iff,H,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,sub_eq_zero,y]
  rw [pool,mem_filter,and_iff_right smallU,entry]
  change (prior m r (minpoly F x) U ∧ _ ∧ _) ↔
    (x≠0 ∧ (minpoly F x).natDegree=m ∧ Dual F m x w ∧ origin n K z ∧
      x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K) ∧
    regular (moment F x w (sample n x y z)) r ∧
    regular (moment F x w (sample n x (x^(n/2)-y) (-z))) r ∧
    (loss=true → nextMinor (moment F x w (sample n x y z)) r=0)
  rw [hu,hv,←eq,←regular_iff he hd hx hw rm.le (U:=U) rfl,
    ←regular_iff he hd hx hw rm.le (U:=X^m-U) rfl]
  by_cases prev : history r (minpoly F x) U
  · rw [←lost_iff he hd hx hw rm (U:=U) rfl prev,prior]
    tauto
  · simp [prior,prev]

def index (p : Point F E) := (p.1,p.2.2.2)

lemma fixed (hn : 5≤n) (he : Module.finrank F E=compressedWidth n) (hr : r<(n-2)/2)
    (hd : (minpoly F x).natDegree=compressedWidth n) (hz : origin n K z) (loss : Bool) :
    ((collection n r K E loss).filter fun p => index p=(x,z)).card =
      (records n r K z (minpoly F x) loss).card := by
  have hx : x≠0 := by
    intro eq
    rw [eq,minpoly.zero,natDegree_X] at hd
    unfold compressedWidth LUCount.c at hd;omega
  have hi := Algebra.IsIntegral.isIntegral (R:=F) x
  have q := minpoly.monic hi
  have hq := mem_primes.mpr ⟨q,minpoly.irreducible hi,hd⟩
  obtain ⟨w,hw⟩ := dual_exists he hd (by unfold compressedWidth LUCount.c;omega)
  rw [←lu_pivot_norm_records hn hz hq hr loss]
  symm
  apply card_bij (fun U _ => (x,w,algebraMap F E z+x^LUCount.c n*aeval x U,z))
  · intro U h
    exact mem_filter.mpr ⟨(eligible hn he hr hd hw hz loss (mem_filter.mp h).1).mp h,rfl⟩
  · intro U h V k eq
    have e : aeval x U=aeval x V := mul_left_cancel₀ (pow_ne_zero _ hx)
      (add_left_cancel (congrArg (fun p : Point F E => p.2.2.1) eq))
    have u : (minpoly F x).degree=↑(compressedWidth n) := (degree_eq_natDegree q.ne_zero).trans (by rw [hd])
    exact short_eq q.ne_zero ((mem_small.mp (mem_filter.mp h).1).trans_eq u.symm)
      ((mem_small.mp (mem_filter.mp k).1).trans_eq u.symm)
      (minpoly.dvd F x (by rw [map_sub,e,sub_self]))
  · rintro ⟨x',v,y,z'⟩ h
    obtain ⟨t,a⟩ := mem_filter.mp h
    obtain ⟨ex,ez⟩ := Prod.mk.inj (show (x',z')=(x,z) from a)
    subst x'
    subst z'
    have k := (entry ..).mp t
    have vw := dual_unique he hd k.1.2.2.1 hw
    subst v
    obtain ⟨U,hu,ev⟩ := LUMoment.rep he hd ((y-algebraMap F E z)/x^LUCount.c n)
    have l : U ∈ small F (compressedWidth n) :=
      mem_small.mpr ((degree_lt_iff_coeff_zero ..).mpr hu)
    have eq : algebraMap F E z+x^LUCount.c n*aeval x U=y := by
      rw [ev,mul_div_cancel₀ _ (pow_ne_zero _ hx),add_sub_cancel]
    exact ⟨U,(eligible hn he hr hd hw hz loss l).mpr (by rw [eq];exact t),by rw [eq]⟩

end
end LUPivotNorm

open Polynomial Finset Classical LUCount LUPoly LUMark LUMoment LUPivotNorm in
theorem lu_pivot_norm_trace_sum {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n r : ℕ} (hn : 5≤n) (he : Module.finrank F E=compressedWidth n)
    (hr : r<(n-2)/2) (K : F) (loss : Bool) :
    (if loss then LUMoment.lost n r K E else LUMoment.both n r K E).card =
      compressedWidth n * ∑ Q ∈ primes F (compressedWidth n),
        ∑ z ∈ univ.filter (LUMoment.origin n K), (records n r K z Q loss).card := by
  let S := collection n r K E loss
  let D := (univ : Finset E).filter fun x => (minpoly F x).natDegree=compressedWidth n
  let Z := univ.filter (LUMoment.origin n K)
  have a (p) (hp : p ∈ S) : LUPivotNorm.index p ∈ D ×ˢ Z := by
    rcases p with ⟨x,w,y,z⟩
    obtain ⟨_,hd,_,hz,_⟩ := ((LUPivotNorm.entry ..).mp hp).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have h := sum_fiberwise_of_maps_to a (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  change S.card = _
  rw [←h,Finset.sum_product,←lu_full_degree_prime_sum he]
  refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  exact LUPivotNorm.fixed hn he hr (mem_filter.mp hx).2 (mem_filter.mp hz).2 loss
