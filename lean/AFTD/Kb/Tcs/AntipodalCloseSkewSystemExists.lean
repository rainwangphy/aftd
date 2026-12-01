import AFTD.Prelude
import AFTD.Kb.Tcs.HammingCloseSkewSystem
import AFTD.Kb.Tcs.CubeRipsAntipodalMatchingExists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# antipodal_close_skew_system_exists

Topic: combinatorics   Node: 1c2f5826b67d

Provenance: helper lemma. step towards shukla_hypercube_rips_collapsibility

For all n and r with 1 ≤ r < n, there exists a close-skew system of radius r and size 2^r in {0,1}^n constructed from an r-dimensional coordinate subcube and its antipodes in an (r+1)-subcube.
-/

/-- Existence of an antipodal coordinate-subcube close-skew system of size 2^r. -/
theorem antipodal_close_skew_system_exists (n r : ℕ) (hr : 1 ≤ r) (hn : r < n) :
    ∃ (v w : Fin (2 ^ r) → Fin n → Bool), hamming_close_skew_system r v w := by
  classical
  let e : Fin (2 ^ r) ≃ (Fin r → Bool) := Fintype.equivOfCardEq (by simp)
  obtain ⟨p,far,near⟩ := cube_rips_antipodal_matching_exists hn
  refine ⟨fun i => p (e i) false, fun i => p (e i) true, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      simp
    · exact near _ _ (e.injective.ne hij) false false
  · intro i
    change r + 1 ≤ hammingDist (p (e i) true) (p (e i) false)
    rw [hammingDist_comm]
    exact far (e i)
  · intro i j hji
    exact near _ _ (e.injective.ne (ne_of_gt hji)) true false
