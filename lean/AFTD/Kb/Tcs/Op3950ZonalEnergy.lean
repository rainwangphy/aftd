import AFTD.Prelude
import AFTD.Kb.Tcs.Op3950ZonalTransport
import AFTD.Kb.Tcs.Op3950RadialMode
import AFTD.Kb.Tcs.GramQuadraticFormSign
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# op3950_zonal_energy

Topic: combinatorics   Node: 1a22761a1a58

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

For unit directions and real weights at nonnegative times assume finite positive Gram representations of the zonal modes through m≥p and the radially weighted vanishing moments of modes 1 through p against all directions in the family. Assume f₀=1, fₖ≤0 above p through m, and qₖ≥max(0,(1−(k/p)²)fₖ) for 1≤k≤p. The ordered weighted pair sum of F plus the Volterra increments with coefficients qₖZₖ is at most the squared sum of the weights.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 5000

open Finset in
theorem op3950_zonal_energy {ι : Type} [Fintype ι] (d p m : ℕ) (hd : 2 ≤ d) (hm : p ≤ m)
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (w u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (f q : ℕ → ℝ) (hf : f 0 = 1)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hcost : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      max 0 ((1 - ((k:ℝ) / (p:ℝ))^2) * f k) ≤ q k)
    (hg : ∀ k ≤ m, ZonalGram.has d (spherical_zonal_term d k))
    (mom : ∀ j < p, ∀ l, ∑ i, w i*op3583_radial_term d p j (Real.exp (u i/p))*
      spherical_zonal_term d (p-j) (inner ℝ (v i) (v l)) = 0) :
    let G := fun j (t : ℝ) => op3583_radial_term d p j (Real.exp (t/p))
    (∑ i, ∑ l, (w i*w l*spherical_zonal_series d m f (inner ℝ (v i) (v l)) +
      w i*w l*(∑ j ∈ range p, q (p-j)*spherical_zonal_term d (p-j) (inner ℝ (v i) (v l)) *
        PowerSweep.ker (PowerSweep.inc (G j)) (u i) (u l)))) ≤ (∑ i, w i)^2 := by
  intro G
  let M := fun k i l => spherical_zonal_term d k (inner ℝ (v i) (v l))
  let K := fun j i l => PowerSweep.ker (PowerSweep.inc (G j)) (u i) (u l)
  let L := fun j i l => w i*w l*M (p-j) i l*(f (p-j)+q (p-j)*K j i l)
  let R := fun k i l => f k*(w i*w l*M k i l)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have gram (k) (hk : k ≤ m) : ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i l,
      M k i l = ∑ j, A j i*A j l := by
    obtain ⟨n,A,hA⟩ := hg k hk
    exact ⟨n,fun j i => A j (v i),fun i l => hA _ _ (hv i) (hv l)⟩
  have low (j) (hj : j∈range p) : (∑ i, ∑ l, L j i l) ≤ 0 := by
    have h := mem_range.mp hj
    exact op3950_radial_mode d hd' p j h _ _ (hcost (p-j) (by omega) (by omega))
      w u hu (M (p-j)) (gram _ (by omega)) (mom j h)
  have high (k) (hk : k∈Ico (p+1) (m+1)) : (∑ i, ∑ l, R k i l) ≤ 0 := by
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    simp only [R,←mul_sum]
    exact mul_nonpos_of_nonpos_of_nonneg (htail k (by omega) (by omega))
      ((gram_quadratic_form_sign (M k) w).1 (gram _ (by omega)))
  have split (i l) :
      w i*w l*spherical_zonal_series d m f (inner ℝ (v i) (v l)) +
        w i*w l*(∑ j ∈ range p, q (p-j)*M (p-j) i l*K j i l) =
      w i*w l + (∑ j ∈ range p, L j i l) + ∑ k ∈ Ico (p+1) (m+1), R k i l := by
    have s : spherical_zonal_series d m f (inner ℝ (v i) (v l)) =
        spherical_zonal_series d p f (inner ℝ (v i) (v l)) +
        ∑ k ∈ Ico (p+1) (m+1), f k * M k i l := by
      rw [spherical_zonal_series_eq_sum_term,spherical_zonal_series_eq_sum_term]
      exact (sum_range_add_sum_Ico _ (Nat.succ_le_succ hm)).symm
    rw [s,DualSweep.series _ _ hd,hf]
    change w i*w l*(1+(∑ j ∈ range p, f (p-j)*M (p-j) i l)+_) + _ = _
    rw [mul_add,mul_add,mul_one,mul_sum,mul_sum,mul_sum,add_right_comm,
      add_assoc (w i*w l),←sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg (_ + ·) (sum_congr rfl fun j _ => ?_))
      (sum_congr rfl fun k _ => ?_)
    · unfold L; ring
    unfold R; ring
  change (∑ i, ∑ l, (w i*w l*spherical_zonal_series d m f (inner ℝ (v i) (v l)) +
    w i*w l*(∑ j ∈ range p, q (p-j)*M (p-j) i l*K j i l))) ≤ _
  simp_rw [split,sum_add_distrib]
  rw [←sum_mul_sum,←sq]
  apply le_trans (add_le_of_nonpos_right _)
  · apply add_le_of_nonpos_right
    simp_rw [sum_comm (s := (univ : Finset ι)) (t := range p)]
    exact sum_nonpos low
  simp_rw [sum_comm (s := (univ : Finset ι)) (t := Ico (p+1) (m+1))]
  exact sum_nonpos high
