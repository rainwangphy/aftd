import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040OptimizerLowBand

/-!
# spherical_design_lp_bounded

Topic: combinatorics   Node: 71dec4e0002d

Provenance: helper lemma. Helper for OP-4252. OP-4252, the proposed subthreshold extension of Hexagon 2612.00434v1, Theorem 1. The preprint gives Fisher optimality for d at least n²+2. The proportional-strength regime of arXiv:2612.00830 differs from the transition here.

For any dimension d ≥ 2 and natural strength p, the set of unrestricted spherical design LP values contains one and is bounded above.
-/

open Finset
set_option maxHeartbeats 1300000

theorem spherical_design_lp_bounded (d p : ℕ) (hd : 2 ≤ d) :
    1 ∈ spherical_design_lp_values d p ∧ BddAbove (spherical_design_lp_values d p) := by
  constructor
  · refine ⟨0,fun _ => 1,rfl,fun k h hk => False.elim (by omega),?_,?_⟩
    · intro z _
      simp [spherical_zonal_series_eq_sum_term,(spherical_zonal_term_one d 0 hd).2]
    · simp [spherical_zonal_series_eq_sum_term,(spherical_zonal_term_one d 0 hd).2]
  let C (k : ℕ) := 1 / DesignMass.scale d k
  refine ⟨∑ k ∈ range (p+1), C k, ?_⟩
  rintro _ ⟨m,f,hf,ht,hF,rfl⟩
  let g (k : ℕ) := if k ≤ m then f k else 0
  have trg (k : ℕ) : 0 < C k := one_div_pos.mpr (DesignMass.positiveScale d hd k)
  have ub (k : ℕ) (hk : k ≤ m) : f k ≤ C k := by
    have repr : DesignMass.Rep d (spherical_zonal_series d m f) 1 := ⟨m,f,hf,fun z => rfl⟩
    have prod := DesignMass.product d k hd m g (fun i hi => if_neg (by omega))
    rw [show spherical_zonal_series d m g = spherical_zonal_series d m f from
      funext (DesignMass.extend d m m le_rfl f),show g k = f k from if_pos hk] at prod
    have h := DesignMass.positive d hd (DesignMass.add d repr prod 1 (-1)) (by
      intro z hz
      have h := mul_le_mul_of_nonneg_right (DesignMass.atMostOne d hd z hz k) (hF z hz)
      linarith)
    exact (le_div_iff₀ (DesignMass.positiveScale d hd k)).mpr (by linarith)
  change spherical_zonal_series d m f 1 ≤ _
  rw [spherical_zonal_series_eq_sum_term]
  calc
    _ ≤ ∑ k ∈ range (m+1), if k ≤ p then C k else 0 := by
      apply sum_le_sum
      intro k hk
      rw [(spherical_zonal_term_one d k hd).1,mul_one]
      have km := mem_range.mp hk
      split
      · exact ub k (by omega)
      · exact ht k (by omega) (by omega)
    _ ≤ _ := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
      · exact fun i _ _ => (trg i).le
