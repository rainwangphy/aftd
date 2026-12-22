import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.Op4040FixedCutoffOptimum
import AFTD.Kb.Tcs.Op4040ZonalZeroMean
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering

/-!
# op4040_contact_quadrature

Topic: combinatorics   Node: f84afbe5812d

Provenance: helper lemma. OP-4040, IN-2560. Optimization route to the design LP in arXiv:2612.00830 for the unequal-radius question in arXiv:2612.17520. See the cubic resolvent calculation in experiments 73676 to 73680 and op4040_third_sign.

At any optimum of the fixed cutoff zonal design program there is a finite probability measure on the endpoint one and the zeros of the test in the interval. Its moments of orders one through m are nonnegative and vanish through p and at every nonzero tail coefficient. Its mass at one times the optimal value is one.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open Finset
namespace ZonalShift

lemma finiteContacts (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hf : f 0 = 1) :
    Set.Finite {z : ℝ | |z| ≤ 1 ∧ (z=1 ∨ spherical_zonal_series d m f z=0)} := by
  have ne : poly d m f ≠ 0 := by
    intro h
    exact one_ne_zero (hf.symm.trans (independent d m hd f h 0 (by omega)))
  apply (((Polynomial.finite_setOfPred_isRoot ne).image (fun x => 2*x-1)).insert 1).subset
  rintro z ⟨_,rfl|he⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  refine ⟨(1+z)/2,?_,by ring⟩
  change (poly d m f).eval _=0
  simpa only [poly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,←value,
    spherical_zonal_series_eq_sum_term] using he

lemma separate (m : ℕ) (S : Set (Fin m → ℝ)) (hs : S.Finite) (A : Fin m → Prop)
    (no : ∀ h : Fin m → ℝ, (∀ i, A i → h i ≤ 0) →
       (∀ z ∈ S, 0 < ∑ i, h i*z i) → False) :
    ∃ x ∈ convexHull ℝ S, (∀ i, 0 ≤ x i) ∧ ∀ i, ¬A i → x i=0 := by
  classical
  let C := {x : Fin m → ℝ | ∀ i, 0 ≤ x i ∧ (¬A i → x i=0)}
  have cc : Convex ℝ C := by
    intro x hx y hy a b ha hb _ i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),fun h => ?_⟩
    simp [(hx i).2 h,(hy i).2 h]
  have cl : IsClosed C := by
    apply allClosed
    intro i
    apply IsClosed.inter (isClosed_le continuous_const (continuous_apply i))
    change IsClosed {x : Fin m → ℝ | ¬A i → x i=0}
    by_cases h : A i
    · simp [h]
    simpa [h] using (isClosed_eq (continuous_apply i) (continuous_const (y:=(0:ℝ))) :
      IsClosed {x : Fin m → ℝ | x i=0})
  by_cases hd : Disjoint C (convexHull ℝ S)
  · obtain ⟨L,u,v,lo,lt,hi⟩ := geometric_hahn_banach_closed_compact cc cl
      (convex_convexHull _ _) (hs.isCompact_convexHull ℝ) hd
    have hu : 0 < u := by
      simpa only [map_zero] using lo 0 (by intro i; simp)
    let e := fun i : Fin m => Pi.single (M:=fun _ => ℝ) i (1:ℝ)
    exfalso
    apply no (fun i => L (e i))
    · intro i h
      by_contra! pos
      have t : (u / L (e i)) • e i ∈ C := by
        intro j
        by_cases g : j=i
        · subst j
          simp [e,h,(div_pos hu pos).le]
        simp [e,g]
      have z := lo _ t
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne'] at z
      exact lt_irrefl _ z
    intro z hz
    have eZ : ∑ i, z i • e i = z := by
      ext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    have pos := hu.trans (lt.trans (hi _ (subset_convexHull ℝ S hz)))
    rw [←eZ,map_sum] at pos
    simpa only [map_smul,smul_eq_mul,mul_comm] using pos
  obtain ⟨z,hc,hz⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨z,hz,fun i => (hc i).1,fun i => (hc i).2⟩

end ZonalShift

open ZonalShift in
theorem op4040_contact_quadrature (d p m : ℕ) (hd : 2 ≤ d)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1) :
    ∃ (ι : Type) (s : Finset ι) (w z : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i=1 ∨ spherical_zonal_series d m f (z i)=0)) ∧
      ∑ i ∈ s, w i=1 ∧
      (∀ k, 1 ≤ k → k ≤ m →
        let u := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
        0 ≤ u ∧ (k ≤ p ∨ f k ≠ 0 → u=0)) ∧
      (∑ i ∈ s, if z i=1 then w i else 0)*spherical_zonal_series d m f 1=1 := by
  classical
  let T := {z : ℝ | |z| ≤ 1 ∧ (z=1 ∨ spherical_zonal_series d m f z=0)}
  let V (z : ℝ) (i : Fin m) := spherical_zonal_term d (i.val+1) z
  let A := fun i : Fin m => p < i.val+1 ∧ f (i.val+1)=0
  have no (g : Fin m → ℝ) (hg : ∀ i, A i → g i ≤ 0)
      (pos : ∀ y ∈ V '' T, 0 < ∑ i, g i*y i) : False := by
    let h : ℕ → ℝ := fun k => if k=0 then 0 else if h : k-1 < m then g ⟨k-1,h⟩ else 0
    have h0 : h 0=0 := by simp [h]
    have val (z : ℝ) (hz : z ∈ T) : 0 < spherical_zonal_series d m h z := by
      rw [spherical_zonal_series_eq_sum_term,sum_range_succ',h0,zero_mul,add_zero,←Fin.sum_univ_eq_sum_range]
      simpa [h,V] using pos (V z) ⟨z,hz,rfl⟩
    have q := val 1 (by simp [T])
    let r := spherical_zonal_series d m h 1
    have pr : 0 < r := q
    let a := spherical_zonal_series d m f 1
    have pa : 0≤a := hF 1 (by simp)
    let b := fun k => -r*f k+a*h k
    have bv (z : ℝ) : spherical_zonal_series d m b z =
        -r*spherical_zonal_series d m f z+a*spherical_zonal_series d m h z := by
      simp only [b,spherical_zonal_series_eq_sum_term,add_mul,mul_sum,sum_add_distrib,mul_assoc]
    have b1 : spherical_zonal_series d m b 1=0 := by
      rw [bv]
      change -r*a+a*r=0
      ring
    have bt (k : ℕ) (pk : p < k) (km : k ≤ m) (e : f k=0) : b k ≤ 0 := by
      have t := hg ⟨k-1,by omega⟩ ⟨by dsimp;omega,by dsimp; rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
      simpa [b,h,e,show k≠0 by omega,show k-1 < m by omega] using mul_nonpos_of_nonneg_of_nonpos pa t
    have zc : ∀ z : ℝ, |z| ≤ 1 → spherical_zonal_series d m f z=0 →
        0 ≤ spherical_zonal_series d m b z := by
      intro z hz e
      rw [bv,e,mul_zero,zero_add]
      exact mul_nonneg pa (val z ⟨hz,Or.inr e⟩).le
    have u := op4040_zonal_variation d p m hd f hf ht hF best b bt b1 zc
    simp only [b,h0,hf,if_true,mul_one,mul_zero,add_zero] at u
    linarith
  obtain ⟨x,hx,hpos,hzero⟩ := separate m (V '' T) ((finiteContacts d m hd f hf).image V) A no
  rw [_root_.convexHull_eq] at hx
  obtain ⟨ι,s,w,y,hw,hw1,hy,hx⟩ := hx
  choose! z hz hzy using (fun i h => (show ∃ u ∈ T, V u = y i from hy i h))
  have mo (k : ℕ) (kl : 1 ≤ k) (km : k ≤ m) :
      let u := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
      0 ≤ u ∧ (k ≤ p ∨ f k ≠ 0 → u=0) := by
    let j : Fin m := ⟨k-1,by omega⟩
    have jv : j.val+1=k := Nat.sub_add_cancel kl
    have h := congrFun hx j
    simp only [centerMass,hw1,inv_one,one_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    have he : (∑ i ∈ s, w i*spherical_zonal_term d k (z i))=x j := by
      refine Eq.trans (sum_congr rfl fun i hi => ?_) h
      rw [←hzy i hi]
      simp only [V,jv]
    dsimp only
    rw [he]
    exact ⟨hpos j,fun g => hzero j (by
      unfold A
      rw [jv]
      intro h
      exact g.elim (fun w => (not_lt.mpr w) h.1) (fun w => w h.2))⟩
  refine ⟨ι,s,w,z,fun i h => ⟨hw i h,hz i h⟩,hw1,mo,?_⟩
  calc
    _ = ∑ i ∈ s, w i*spherical_zonal_series d m f (z i) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      by_cases h : z i=1
      · simp [h]
      simp [h,(hz i hi).2.resolve_left h]
    _ = ∑ k ∈ range (m+1), f k*(∑ i ∈ s, w i*spherical_zonal_term d k (z i)) := by
      simp only [spherical_zonal_series_eq_sum_term,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    _ = 1 := by
      rw [sum_eq_single 0]
      · simp only [hf,(spherical_zonal_term_one d 0 hd).2,mul_one,hw1]
      · intro k hk ne
        by_cases e : f k=0
        · simp [e]
        rw [(mo k (by omega) (Nat.le_of_lt_succ (mem_range.mp hk))).2 (Or.inr e),mul_zero]
      simp
