import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040EndpointLpBound
import AFTD.Kb.Tcs.Op4040EndpointPositive
import AFTD.Kb.Tcs.ConstantDistancePotentialFisherRigidity
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalDesignFisherNumber

/-!
# op4040_full_transfer_endpoint_range

Topic: combinatorics   Node: 9c15ad60ca40

Provenance: original. Related work: OP-4040, IN-2827. Finish the endpoint argument outlined in IN-2573 for the distance potentials of arXiv:2612.17520 and the ordinary program of arXiv:2612.00830. Compare the stronger threshold for the ordinary program in https://hexagonmath.org/pdf/2612.00434v1, Theorem 1.

For natural numbers d, n, m, N with n≥1, d≥1024 n², m≥2n and N>0, take N unit vectors v_i in real Euclidean d-space and N positive real radii r_i. Suppose there is a real C such that for every unit vector u the sum over i of the 4n-th powers of the distances from u to r_i v_i equals C. For every function f from the natural numbers to the reals with f(0)=1 and f(k)≤0 for all 2n<k≤m, let F be the spherical zonal series of f in dimension d through degree m. If F(z)≥0 whenever |z|≤1, then F(1)≤N and, if F(1)=N, every two radii agree and the indexed unit directions v form a spherical moment design of strength 2n, including injectivity.
-/

theorem op4040_full_transfer_endpoint_range (d n m N : ℕ) (hn : 1 ≤ n)
    (hd : 1024*n^2 ≤ d) (hm : 2*n ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*(2*n))) = C)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, 2*n < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      (∀ i j, r i = r j) ∧ is_spherical_moment_design (2*n) v) := by
  let a (i : Fin N) := r i • v i
  have norm (i : Fin N) : ‖a i - 0‖ = r i := by
    simp [a,norm_smul,hv,abs_of_pos (hr i)]
  have nz (i : Fin N) : a i ≠ 0 := by
    have t : 0 < ‖a i - 0‖ := by rw [norm]; exact hr i
    simpa using t
  have d2 := (DesignEndpoint.large d n hd hn).1
  obtain ⟨C,hC⟩ := hc
  obtain ⟨lb,eq⟩ := constant_distance_potential_fisher_rigidity d (2*n) N d2 (by omega)
    a 0 1 one_pos ⟨⟨0,hN⟩,nz _⟩ ⟨C,fun x hx => hC x (by simpa using hx)⟩
  have lower : (spherical_design_fisher_number d (2*n) : ℝ) ≤ N := by
    have e : {i : Fin N | a i ≠ 0} = Set.univ := Set.eq_univ_of_forall nz
    rw [e,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at lb
    exact_mod_cast lb
  have upper := op4040_endpoint_lp_bound d n m hn hd hm f hf ht hF
  refine ⟨upper.trans lower,fun h => ?_⟩
  rw [h] at upper
  have num : N = spherical_design_fisher_number d (2*n) := by
    exact_mod_cast (le_antisymm upper lower)
  obtain ⟨inj,R,hR,hrR,mom⟩ := eq num
  have val (i : Fin N) : r i = R := (norm i).symm.trans (hrR i)
  have unit (i : Fin N) : R⁻¹ • (a i - 0) = v i := by
    rw [sub_zero, show a i = R • v i by rw [← val i],inv_smul_smul₀ hR.ne']
  refine ⟨fun i j => (val i).trans (val j).symm,?_,hv,?_⟩
  · intro i j hij
    apply inj
    simp only [a,val,hij]
  · intro k kl ku x y hx hy
    simpa only [unit] using (mom k kl ku x hx).trans (mom k kl ku y hy).symm
