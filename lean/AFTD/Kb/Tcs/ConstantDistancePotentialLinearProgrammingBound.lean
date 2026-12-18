import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTermJacobiEigen
import AFTD.Kb.Tcs.GramQuadraticFormSign
import AFTD.Kb.Tcs.UnitSubSmulPowEq
import AFTD.Kb.Tcs.Op3583MomentsAtEqualRadii
import AFTD.Kb.Tcs.Op3583AllDegreeMoments
import AFTD.Kb.Tcs.Op3950WeightedCount
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583VolterraOuter
import AFTD.Kb.Tcs.Op3950ZonalBridge
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3950ZonalEnergy
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.Op3950ZonalTransport

/-!
# constant_distance_potential_linear_programming_bound

Topic: combinatorics   Node: 2e1bd20052ac

Provenance: original. Related work: AFTD follow-up to OP-3583. Khandhawit arXiv:2612.17520 §4.4 and Salmon arXiv:2612.00830 §2 motivate the new coupled polynomial conditions. Jacobi parameters use the existing shifted_jacobi_polynomial convention.

Let d,p,m,N be natural numbers with d≥2, m≥p≥2 and N>0. For unit directions vᵢ in real d-space and positive radii rᵢ indexed by Fin N suppose ∑ᵢ ‖u−rᵢvᵢ‖^(2p) is constant for all unit u. Take real sequences f,q on ℕ with f₀=1, 0<q₀≤1, fₖ≤0 for p<k≤m and qₖ≥max(0,(1−(k/p)²)fₖ) for 1≤k≤p, using real division. Suppose F=spherical_zonal_series d m f and Q=spherical_zonal_series d p q are both nonnegative on [−1,1]. Write wᵢ=rᵢ^p. Then the sum over all ordered pairs i,j including i=j of wᵢ wⱼ F(⟨vᵢ,vⱼ⟩) is at most q₀ N ∑ᵢ wᵢ² + (1−q₀)(∑ᵢ wᵢ)². Also F(1)≤N. If F(1)=N then all radii coincide and is_spherical_moment_design p v holds (distinct unit directions and rotation-invariant directional moments of orders 1 through p).
-/

open Finset
set_option maxHeartbeats 5500000
set_option maxRecDepth 4800

theorem constant_distance_potential_linear_programming_bound
    (d p m N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (f q : ℕ → ℝ) (hf : f 0 = 1) (hq : 0 < q 0 ∧ q 0 ≤ 1)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hcost : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      max 0 ((1 - ((k:ℝ) / (p:ℝ))^2) * f k) ≤ q k)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (hQ : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d p q z) :
    (∑ i, ∑ j, (r i)^p * (r j)^p * spherical_zonal_series d m f
      (inner ℝ (v i) (v j))) ≤
      q 0 * (N:ℝ) * (∑ i, ((r i)^p)^2) + (1 - q 0) * (∑ i, (r i)^p)^2 ∧
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      (∀ i j, r i = r j) ∧ is_spherical_moment_design p v) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨H,h0,ha,he⟩ := op3583_all_degree_expansion d hd' m
  obtain ⟨b,hb⟩ := op3950_zonal_bridge d m hd H ha (fun k hk => he k hk 1 le_rfl)
  have act := fun k (hk : k ≤ p) => ha k (hk.trans hm)
  have ex := fun k (hk : k ≤ p) => he k (hk.trans hm)
  let T := fun i => (r i+(r i)⁻¹)/2
  let w := fun i => (r i)^p
  let u := fun i => p*Real.log (T i)
  let G := fun j (t : ℝ) => op3583_radial_term d p j (Real.exp (t/p))
  let F := fun i l => spherical_zonal_series d m f (inner ℝ (v i) (v l))
  let L := fun i l => w i*w l*(∑ j ∈ range p,
    q (p-j)*spherical_zonal_term d (p-j) (inner ℝ (v i) (v l)) *
      PowerSweep.ker (PowerSweep.inc (G j)) (u i) (u l))
  have ht (i) : 1 ≤ T i := by
    have hi := hr i
    unfold T
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hu (i) : 0 ≤ u i := mul_nonneg pp.le (Real.log_nonneg (ht i))
  have pw (i) : 0 < w i := pow_pos (hr i) p
  have const : ∃ K, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 →
      (∑ i, (r i)^p * (T i - inner ℝ y (v i))^p) = K := by
    obtain ⟨C,hC⟩ := hc
    refine ⟨C / (2:ℝ)^p,fun y hy => ?_⟩
    apply (eq_div_iff (by positivity)).2
    rw [←hC y hy,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [unit_sub_smul_pow_eq _ _ _ hy (hv i) (hr i) p,mul_pow]
    unfold T
    ring
  have moments := op3583_all_degree_moments hd H h0 act (ex p le_rfl) v hv r T ht const
  have mom (j) (hj : j < p) (l) : ∑ i, w i*G j (u i)*
      spherical_zonal_term d (p-j) (inner ℝ (v i) (v l)) = 0 := by
    trans b (p-j)*(∑ i, (r i)^p*op3583_radial_term d p j (T i)*H (p-j) (inner ℝ (v l) (v i)))
    · rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have e : Real.exp (u i/p) = T i := by
        rw [show u i/(p:ℝ) = Real.log (T i) by unfold u; field_simp,Real.exp_log (by linarith [ht i])]
      unfold G w
      rw [e,(hb (p-j) (by omega)).1,real_inner_comm (v i) (v l)]
      ring
    rw [moments j hj _ (hv l),mul_zero]
  have energy := op3950_zonal_energy d p m hd hm v hv w u hu f q hf htail hcost
    (fun k hk => (hb k hk).2) mom
  have inner_le (i l) : |inner ℝ (v i) (v l)| ≤ 1 := by
    simpa [hv] using abs_real_inner_le_norm (v i) (v l)
  have gap (i l) :
      0 ≤ q 0*(((w i)^2+(w l)^2)/2 - w i*w l) + L i l ∧
      (q 0*(((w i)^2+(w l)^2)/2 - w i*w l) + L i l = 0 → r i = r l) := by
    have tr := op3950_zonal_transport d p hd hp H h0 act ex b (fun k hk => (hb k (hk.trans hm)).1)
      q hq.1 hQ _ (inner_le i l) _ _ (hu i) (hu l)
    have a : w i*w l*q 0 ≤ w i*w l*(q 0*PowerSweep.base (u i) (u l)) + L i l := by
      have z := mul_le_mul_of_nonneg_left tr (mul_pos (pw i) (pw l)).le
      rw [mul_add] at z
      exact z
    by_cases e : r i = r l
    · refine ⟨?_,fun _ => e⟩
      have eu : u i = u l := by simp [u,T,e]
      have ew : w i = w l := by simp [w,e]
      have eb : PowerSweep.base (u i) (u l) = 1 := by
        rw [eu,PowerSweep.base,div_self (Real.exp_pos _).ne']
        norm_num
      rw [eb,ew] at a
      rw [ew]
      linarith only [a]
    have h : w i*w l*PowerSweep.base (u i) (u l) < ((w i)^2+(w l)^2)/2 :=
      op3583_volterra_outer p (by omega) _ _ (hr i) (hr l) e
    have s := mul_lt_mul_of_pos_left h hq.1
    exact ⟨by linarith only [a,s], fun hz => by linarith only [a,s,hz]⟩
  obtain ⟨bound,count,eq⟩ := op3950_weighted_count hN w pw (q 0) (spherical_zonal_series d m f 1)
    hq.2 F L (fun i l => hF _ (inner_le i l)) (fun i => by simp [F,hv])
    (fun i l => (gap i l).1) energy
  refine ⟨bound,count,fun tight => ?_⟩
  obtain ⟨gz,off⟩ := eq tight
  have same (i l) : r i = r l := (gap i l).2 (gz i l)
  refine ⟨same,?_,hv,?_⟩
  · intro i l h
    by_contra ne
    have z := off i l ne
    have pos : 0 < (N:ℝ) := by exact_mod_cast hN
    simp [F,h,hv,tight,pos.ne'] at z
  let i₀ : Fin N := ⟨0,hN⟩
  have vanish (j) (hj : j < p) (y) (hy : ‖y‖ = 1) :
      (∑ i, H (p-j) (inner ℝ y (v i))) = 0 := by
    have hco := mul_pos (pow_pos (hr i₀) p) (op3583_radial_term_pos hd' hj.le (ht i₀))
    apply mul_left_cancel₀ hco.ne'
    rw [mul_zero,mul_sum]
    refine Eq.trans ?_ (moments j hj y hy)
    refine sum_congr rfl fun i _ => ?_
    dsimp only [T]
    rw [same i i₀]
  have hdes := op3583_moments_at_equal_radii hd H h0 (fun k hk => ex k hk 1 le_rfl) v hv vanish
  intro k hk hkp x y hx hy
  exact (hdes k hk hkp x hx).trans (hdes k hk hkp y hy).symm
