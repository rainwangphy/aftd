import AFTD.Prelude
import AFTD.Kb.Tcs.DistanceRadialZonalCertificate
import AFTD.Kb.Tcs.Op4040InverseProductMidpoint
import AFTD.Kb.Tcs.Op4040RadialSquareFactorization
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op4040MixedProfiles
import AFTD.Kb.Tcs.Op4040RadialFactorShift
import AFTD.Kb.Tcs.Op4040ShellMidpoint
import AFTD.Kb.Tcs.Op4040PhysicalPairCost
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.C

/-!
# op4040_mixed_certificate

Topic: combinatorics   Node: edd2ddf0b59a

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

For d,p at least two, positive radii of any finite list, and a nonnegative zonal polynomial of mean one with coefficients nonnegative strictly between degrees zero and p and nonpositive from p+1 through its cutoff, there is a radial zonal certificate at level equal to the value of the polynomial at one. Degree p is unrestricted.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 4500
namespace MixedCertificate
open Real Filter Topology Finset

lemma low {d : ℝ} {p j N : ℕ} (hd : 2 ≤ d) (hj : j ≤ p)
    (ρ : ℝ → ℝ) (pr : ∀ t : ℝ, 0 < t → 0 < ρ t)
    (dh : let h := fun x => ((sinh (ρ x))^2)⁻¹
          ∀ x : ℝ, 0 < x → HasDerivAt h (((1+h x)/h x)^p*h x/(h x+p)) x)
    (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i) (hu : ∑ i, u i = 0) :
    (∑ i, ∑ l, u i*u l*((op3583_radial_term d p j (cosh (ρ ((a i+a l)/2))))^2)⁻¹) ≤ 0 := by
  obtain ⟨c,hc,eq⟩ := op4040_radial_square_factorization hd hj
  let h := fun x => ((sinh (ρ x))^2)⁻¹
  have ph (x : ℝ) (hx : 0 < x) : 0 < h x := inv_pos.mpr (pow_pos (sinh_pos_iff.mpr (pr x hx)) _)
  apply le_trans _ (op4040_inverse_product_midpoint hj a u ha hu
    (fun i => 1+c i) (fun i => le_add_of_nonneg_right (hc i)) h ph dh)
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_)
  rw [op4040_radial_factor_shift c eq _ _ (by simp [h,cosh_sq']) (ph _ (half_pos (add_pos (ha i) (ha l))))]

lemma series (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hf : f 0 = 1) (z : ℝ) :
    spherical_zonal_series d m f z = 1 + ∑ k ∈ Icc 1 m, f k*spherical_zonal_term d k z := by
  have e : range (m+1) = insert 0 (Icc 1 m) := by
    ext k; simp; omega
  rw [spherical_zonal_series_eq_sum_term,e,sum_insert (by simp),hf,
    congrFun (spherical_zonal_term_one d 0 hd).2 z]
  simp

lemma cont {G : ℝ → ℝ} (cg : ContinuousOn G (Set.Ici 0)) {x : ℝ} {f : ℝ → ℝ}
    (pt : ∀ t : ℝ, 0 < t → 0 < f t) (hx : 0 ≤ x) (e : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun t => G (f t)) atTop (𝓝 (G x)) := by
  apply (cg x hx).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨e,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (pt t ht).le

end MixedCertificate

open Real Filter Topology Finset MixedCertificate in
theorem op4040_mixed_certificate {d p m N : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (f : ℕ → ℝ) (hf : f 0=1)
    (hlow : ∀ k : ℕ, 1 ≤ k → k < p → 0 ≤ f k)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    ∃ K : ℕ → Fin N → Fin N → ℝ,
      distance_radial_zonal_certificate d p m r K (spherical_zonal_series d m f 1) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨ρ,A,M,pr,cr,dh,pa,ta,tm,diag,cost⟩ := op4040_shell_midpoint d hd' p hp
  obtain ⟨G,pg,cg,eg,tail,test⟩ := op4040_mixed_profiles d p hd hp ρ pr cr dh
  let X := fun i => |log (r i)|
  have px (i) : 0 ≤ X i := abs_nonneg _
  let a := fun t i => A t (X i)
  let b := fun t i j => (a t i+a t j)/2
  let Y := fun i j => M (X i) (X j)
  have py (i j) : 0 ≤ Y i j := (tm _ _ (px i) (px j)).1
  have ha (t : ℝ) (ht : 0 < t) (i) : 0 < a t i := pa _ _ ht (px i)
  have hb (t : ℝ) (ht : 0 < t) (i j) : 0 < b t i j := half_pos (add_pos (ha t ht i) (ha t ht j))
  have ua (k i) : Tendsto (fun t => G k (ρ (a t i))) atTop (𝓝 (G k (X i))) :=
    cont (cg k) (fun t ht => pr _ (ha t ht i)) (px i) (ta _ (px i))
  have ub (k i j) : Tendsto (fun t => G k (ρ (b t i j))) atTop (𝓝 (G k (Y i j))) :=
    cont (cg k) (fun t ht => pr _ (hb t ht i j)) (py i j) (tm _ _ (px i) (px j)).2
  let B := fun k i j => G k (X i)*G k (X j)/G k (Y i j)^2
  let K := fun k i j => f k*B k i j
  have diagB (k i) : B k i i = 1 := by
    unfold B Y
    rw [diag _ (px i),←sq,div_self (pow_ne_zero _ (pg k _ (px i)).ne')]
  refine ⟨K,?_,?_,?_⟩
  · intro k hk km u hu
    let v := fun i => u i * G k (X i)
    have hz (le : k ≤ p) : ∑ i, v i = 0 := by
      have e (i) : v i = u i * op3583_radial_term d p (p-k) ((r i+(r i)⁻¹)/2) := by
        unfold v X
        rw [eg k le,cosh_abs,cosh_log (hr i)]
      simp_rw [e]; exact hu le
    have vt (i j) := (((ub k i j).pow 2).inv₀ (pow_ne_zero _ (pg k _ (py i j)).ne')).const_mul
      (v i*v j)
    apply le_trans _ (show (f k * ∑ i, ∑ j, v i*v j * ((G k (Y i j))^2)⁻¹) ≤ 0 from ?_)
    · rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun i _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold K B v
      ring
    rcases lt_trichotomy k p with lo|rfl|hi
    · apply mul_nonpos_of_nonneg_of_nonpos (hlow _ hk lo)
      refine le_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => vt i j) ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have h := low hd' (Nat.sub_le p k) ρ pr dh (a t) v (ha t ht) (hz lo.le)
      simp_rw [eg k lo.le]
      exact h
    · have z := hz le_rfl
      have gp (x) : G k x = 1 := by
        rw [eg k le_rfl,Nat.sub_self]
        rfl
      simp only [gp,one_pow,inv_one,mul_one,←mul_sum,z,mul_zero,sum_const_zero,le_refl]
    · apply mul_nonpos_of_nonpos_of_nonneg (htail k hi km)
      refine ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => vt i j) ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact tail k hi (a t) v (ha t ht)
  · intro i
    simp only [K, diagB, mul_one, series d m hd f hf,le_refl]
  intro i j _ z hz
  let U := fun k t => G k (ρ (a t i))*G k (ρ (a t j))/G k (ρ (b t i j))^2
  have u (k) : Tendsto (U k) atTop (𝓝 (B k i j)) :=
    ((ua k i).mul (ua k j)).div ((ub k i j).pow 2) (pow_ne_zero _ (pg k _ (py i j)).ne')
  have bound : 0 ≤ B 0 i j + ∑ k ∈ Icc 1 m, K k i j*spherical_zonal_term d k z := by
    refine ge_of_tendsto ((u 0).add (tendsto_finsetSum _ fun k _ =>
      ((u k).const_mul (f k)).mul_const (spherical_zonal_term d k z))) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact test m f (fun w hw => (series d m hd f hf w) ▸ hF w hw) _ _ (ha t ht i) (ha t ht j) z hz
  have c := cost (X i) (X j) (px i) (px j)
  have e (x) : G 0 x = op3583_radial_term d p p (cosh x) := by rw [eg 0 (Nat.zero_le _),Nat.sub_zero]
  have ec : B 0 i j = op3583_radial_term d p p (cosh (X i))*op3583_radial_term d p p
      (cosh (X j))/op3583_radial_term d p p (cosh (Y i j))^2 := by simp only [B,e]
  exact op4040_physical_pair_cost p hp _ _ (hr i) (hr j) _ _ bound (ec.trans_le c.1)
    (fun h => ec.trans_lt (c.2 h))
