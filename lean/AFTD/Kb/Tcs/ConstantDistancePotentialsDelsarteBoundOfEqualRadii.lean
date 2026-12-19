import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.ConstantDistancePotentialLinearProgrammingBound
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.UnitSubSmulPowEq
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op3583AllDegreeMoments
import AFTD.Kb.Tcs.Op3583MomentsAtEqualRadii
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3950ZonalEnergy
import AFTD.Kb.Tcs.Op3950ZonalBridge
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# constant_distance_potentials_delsarte_bound_of_equal_radii

Topic: combinatorics   Node: 8e5d7b56e510

Provenance: original. Related work: arXiv:2612.17520

Let d,p,m,N be natural numbers with d ≥ 2, m ≥ p ≥ 2 and N > 0. For unit directions v_i in real d-space and positive radii r_i indexed by Fin N, suppose all radii are equal and the sum over i of ‖u - r_i v_i‖^(2p) is constant for all unit vectors u. Let f be a real sequence with f 0 = 1 and f k ≤ 0 for p < k ≤ m, and let F = spherical_zonal_series d m f be nonnegative on [-1, 1]. Then F(1) ≤ N, and if F(1) = N then the vectors v_i form a spherical p-design.
-/

/-- The Delsarte design bound for constant distance potentials with equal radii (OP-4040 partial). -/
theorem constant_distance_potentials_delsarte_bound_of_equal_radii
    (d p m N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) (hequal : ∀ i j, r i = r j)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      is_spherical_moment_design p v) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨H,h0,ha,he⟩ := op3583_all_degree_expansion d hd' m
  obtain ⟨b,hb⟩ := op3950_zonal_bridge d m hd H ha (fun k hk => he k hk 1 le_rfl)
  have act := fun k (hk : k ≤ p) => ha k (hk.trans hm)
  have ex := fun k (hk : k ≤ p) => he k (hk.trans hm)
  let T := fun i => (r i+(r i)⁻¹)/2
  let w := fun i => (r i)^p
  let u := fun i => p*Real.log (T i)
  let G := fun j (t : ℝ) => op3583_radial_term d p j (Real.exp (t/p))
  have ht (i) : 1 ≤ T i := by
    have hi := hr i
    unfold T
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hu (i) : 0 ≤ u i := mul_nonneg pp.le (Real.log_nonneg (ht i))
  have hw (i) : 0 < w i := pow_pos (hr i) p
  have hT_eq : ∀ i j, T i = T j := by intro i j; unfold T; rw [hequal i j]
  have hu_eq : ∀ i j, u i = u j := by intro i j; unfold u; rw [hT_eq i j]
  let i₀ : Fin N := ⟨0,hN⟩
  have hw_i₀ : 0 < w i₀ := hw i₀
  have const : ∃ K, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 →
      (∑ i, (r i)^p * (T i - inner ℝ y (v i))^p) = K := by
    obtain ⟨C,hC⟩ := hc
    refine ⟨C / (2:ℝ)^p, fun y hy => ?_⟩
    apply (eq_div_iff (by positivity)).2
    rw [←hC y hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [unit_sub_smul_pow_eq _ _ _ hy (hv i) (hr i) p, mul_pow]
    unfold T
    ring
  have moments := op3583_all_degree_moments hd H h0 act (ex p le_rfl) v hv r T ht const
  have mom (j) (hj : j < p) (l) :
      ∑ i, w i * G j (u i) * spherical_zonal_term d (p-j) (inner ℝ (v i) (v l)) = 0 := by
    trans b (p-j) * (∑ i, (r i)^p * op3583_radial_term d p j (T i) * H (p-j) (inner ℝ (v l) (v i)))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Real.exp (u i / (p:ℝ)) = T i := by
        rw [show u i/(p:ℝ) = Real.log (T i) by unfold u; field_simp,
          Real.exp_log (by linarith [ht i])]
      unfold G w
      rw [e, (hb (p-j) (by omega)).1, real_inner_comm (v i) (v l)]
      ring
    rw [moments j hj _ (hv l), mul_zero]
  let q : ℕ → ℝ := fun k => max 0 ((1 - ((k:ℝ) / (p:ℝ))^2) * f k)
  have hcost : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      max 0 ((1 - ((k:ℝ) / (p:ℝ))^2) * f k) ≤ q k := by
    intro k hk1 hkp; rfl
  have hg : ∀ k ≤ m, ZonalGram.has d (spherical_zonal_term d k) :=
    fun k hk => (hb k hk).2
  have energy := op3950_zonal_energy d p m hd hm v hv w u hu f q hf htail hcost hg mom
  dsimp only at energy
  have hker : ∀ (j : ℕ) (i l : Fin N),
      PowerSweep.ker (PowerSweep.inc (G j)) (u i) (u l) = 0 := by
    intro j i l
    rw [hu_eq i l]
    simp [PowerSweep.ker, PowerSweep.inc, PowerSweep.lag]
  have energy' : (∑ i, ∑ l, w i * w l * spherical_zonal_series d m f (inner ℝ (v i) (v l))) ≤
      (∑ i, w i)^2 := by
    refine le_trans ?_ energy
    have hEq : (∑ i, ∑ l, w i * w l * spherical_zonal_series d m f (inner ℝ (v i) (v l))) =
      (∑ i, ∑ l, (w i*w l*spherical_zonal_series d m f (inner ℝ (v i) (v l)) +
        w i*w l*(∑ j ∈ Finset.range p, q (p-j)*spherical_zonal_term d (p-j) (inner ℝ (v i) (v l)) *
          PowerSweep.ker (PowerSweep.inc (G j)) (u i) (u l)))) := by
      congr with i
      congr with l
      simp [hker]
    rw [hEq]
  have inner_le (i l) : |inner ℝ (v i) (v l)| ≤ 1 := by
    simpa [hv] using abs_real_inner_le_norm (v i) (v l)
  have hFnonneg (i l) : 0 ≤ spherical_zonal_series d m f (inner ℝ (v i) (v l)) :=
    hF _ (inner_le i l)
  have heq_w : ∀ i, w i = w i₀ := by intro i; unfold w; rw [hequal i i₀]
  have sumF_le : (∑ i, ∑ l, spherical_zonal_series d m f (inner ℝ (v i) (v l))) ≤ (N:ℝ)^2 := by
    have : (∑ i, ∑ l, w i * w l * spherical_zonal_series d m f (inner ℝ (v i) (v l))) =
        (w i₀)^2 * (∑ i, ∑ l, spherical_zonal_series d m f (inner ℝ (v i) (v l))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [heq_w i, heq_w l]; ring
    have hsumw : (∑ i, w i)^2 = ((N:ℝ) * w i₀)^2 := by
      rw [Finset.sum_congr rfl (fun i _ => heq_w i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hwpos : 0 < (w i₀)^2 := sq_pos_of_ne_zero (ne_of_gt hw_i₀)
    have e := energy'
    rw [this, hsumw] at e
    nlinarith
  have diagonal_le : (N:ℝ) * spherical_zonal_series d m f 1 ≤
      ∑ i, ∑ l, spherical_zonal_series d m f (inner ℝ (v i) (v l)) := by
    calc (N:ℝ) * spherical_zonal_series d m f 1
        = ∑ i : Fin N, spherical_zonal_series d m f 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, ∑ l : Fin N, spherical_zonal_series d m f (inner ℝ (v i) (v l)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hdiag : inner ℝ (v i) (v i) = 1 := by
          rw [real_inner_self_eq_norm_sq, hv i]; norm_num
        rw [←hdiag]
        exact Finset.single_le_sum (f := fun l => spherical_zonal_series d m f (inner ℝ (v i) (v l)))
          (fun l _ => hFnonneg i l) (Finset.mem_univ i)
  have hF1_le : spherical_zonal_series d m f 1 ≤ (N:ℝ) := by
    nlinarith
  have vanish : ∀ (j : ℕ), j < p → ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 →
      (∑ i, H (p-j) (inner ℝ y (v i))) = 0 := by
    intro j hj y hy
    have hcoefpos : 0 < w i₀ * op3583_radial_term d p j (T i₀) :=
      mul_pos hw_i₀ (op3583_radial_term_pos hd' hj.le (ht i₀))
    have hm0 := moments j hj y hy
    have hfactor : (∑ i, (r i)^p * op3583_radial_term d p j (T i) *
        H (p-j) (inner ℝ y (v i))) =
        (w i₀ * op3583_radial_term d p j (T i₀)) *
          (∑ i, H (p-j) (inner ℝ y (v i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hri : (r i)^p = w i₀ := by unfold w; rw [hequal i i₀]
      rw [show T i = T i₀ from hT_eq i i₀, hri]
    rw [hfactor] at hm0
    exact (mul_eq_zero.mp hm0).resolve_left hcoefpos.ne'
  have hdes := op3583_moments_at_equal_radii hd H h0
    (fun k hk => ex k hk 1 le_rfl) v hv vanish
  have moment_equal : ∀ (k : ℕ), 1 ≤ k → k ≤ p →
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ‖y‖ = 1 →
        (∑ i, inner ℝ x (v i) ^ k) = (∑ i, inner ℝ y (v i) ^ k) := by
    intro k hk1 hkp x y hx hy
    exact (hdes k hk1 hkp x hx).trans (hdes k hk1 hkp y hy).symm
  refine ⟨hF1_le, fun tight => ?_⟩
  let g := fun i l : Fin N => spherical_zonal_series d m f (inner ℝ (v i) (v l))
  have hg_nonneg (i l) : 0 ≤ g i l := hFnonneg i l
  have hg_diag (i : Fin N) : g i i = spherical_zonal_series d m f 1 := by
    unfold g
    have hdiag : inner ℝ (v i) (v i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hv i]; norm_num
    rw [hdiag]
  have hdiag_sum : (∑ i, g i i) = (N:ℝ) * spherical_zonal_series d m f 1 := by
    simp_rw [hg_diag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sumF_eq : (∑ i, ∑ l, g i l) = (N:ℝ)^2 := by
    apply le_antisymm
    · simpa [g] using sumF_le
    · calc (N:ℝ)^2 = (N:ℝ) * spherical_zonal_series d m f 1 := by rw [tight]; ring
        _ = ∑ i, g i i := hdiag_sum.symm
        _ ≤ ∑ i, ∑ l, g i l := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.single_le_sum (f := fun l => g i l) (fun l _ => hg_nonneg i l) (Finset.mem_univ i)
  have offsum_zero : (∑ i, ∑ l ∈ (Finset.univ.erase i), g i l) = 0 := by
    have rows : (∑ i, ∑ l, g i l) =
        (∑ i, g i i) + (∑ i, ∑ l ∈ (Finset.univ.erase i), g i l) := by
      have hrow : ∀ i, (∑ l, g i l) = g i i + ∑ l ∈ (Finset.univ.erase i), g i l := by
        intro i
        exact (Finset.add_sum_erase Finset.univ (fun l => g i l) (Finset.mem_univ i)).symm
      simp_rw [hrow]
      rw [Finset.sum_add_distrib]
    rw [sumF_eq, hdiag_sum, tight] at rows
    have : (N:ℝ) * (N:ℝ) = (N:ℝ) * (N:ℝ) + ∑ i, ∑ l ∈ (Finset.univ.erase i), g i l := by
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using rows
    linarith
  have off_rows_zero : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (∑ l ∈ (Finset.univ.erase i), g i l) = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg ?_).1 offsum_zero
    intro i _
    exact Finset.sum_nonneg (fun l _ => hg_nonneg i l)
  have offzero : ∀ i l : Fin N, i ≠ l → g i l = 0 := by
    intro i l hil
    have hl : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩
    have hrow := off_rows_zero i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase i)
      (fun l _ => hg_nonneg i l)).1 hrow l hl
  have hinj : Function.Injective v := by
    intro i l hvl
    by_contra hil
    have hz := offzero i l hil
    have hinner : inner ℝ (v i) (v l) = 1 := by
      rw [hvl, real_inner_self_eq_norm_sq, hv l]; norm_num
    have hzero : spherical_zonal_series d m f 1 = 0 := by
      simpa [g, hinner] using hz
    have : (N:ℝ) = 0 := by rw [←tight, hzero]
    exact hNpos.ne' this
  exact ⟨hinj, hv, moment_equal⟩
