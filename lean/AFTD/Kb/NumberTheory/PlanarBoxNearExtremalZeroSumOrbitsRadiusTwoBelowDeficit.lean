import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarBoxAtomOrbits
import AFTD.Kb.NumberTheory.PlanarBoxEulerSeriesCoeff
import AFTD.Kb.NumberTheory.RadiusTwoSquareMaximumAndFiveSiteGap
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportConstant
import AFTD.Kb.NumberTheory.PlanarBoxEulerFactorTriples
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.PlanarBoxTriangleMergerCount
import AFTD.Kb.NumberTheory.MultisetSquareOrbit
import AFTD.Kb.NumberTheory.PlanarBoxEulerTriangles
import AFTD.Kb.NumberTheory.IntSquareSymmetry
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequence
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit

Topic: elementary_number_theory   Node: 74b321d7fd7f

Provenance: formalization of a published result. Source: arXiv:2610.16562

For m = 2, any integer d < 3, and any natural number s >= 3, Set.ncard (planar_box_atom_orbits 2 d s) = planar_box_euler_series_coeff 2 d s.
-/

lemma planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_euler_triangles_two :
    planar_box_euler_triangles 2 = {(1, 3)} := by
  decide

lemma planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_h_nonneg (m a b : ℕ) (c : ℕ × ℕ × ℕ)
    (hc : c ∈ planar_box_euler_factor_triples m a b) :
    0 ≤ (c.1 : ℤ) + c.2.1 + c.2.2 - 1 := by
  dsimp [planar_box_euler_factor_triples] at hc
  rw [Finset.mem_filter] at hc
  have h := hc.2.1
  linarith

lemma planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_merger_count_zero (m a b : ℕ) (d : ℤ) (s : ℕ)
    (hd : d < (a : ℤ) * b) :
    planar_box_triangle_merger_count m a b d s = 0 := by
  dsimp [planar_box_triangle_merger_count]
  have h_empty : {k : (ℕ × ℕ × ℕ) → ℕ |
      (∀ c, k c ≠ 0 → c ∈ planar_box_euler_factor_triples m a b) ∧
        {c ∈ planar_box_euler_factor_triples m a b | k c ≠ 0}.card + 3 = s ∧
        ∑ c ∈ planar_box_euler_factor_triples m a b, (k c : ℤ) * ((c.1 : ℤ) + c.2.1 + c.2.2 - 1) = d - (a : ℤ) * b} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro k hk
    rcases hk with ⟨_, _, hsum⟩
    have h_nonneg : 0 ≤ ∑ c ∈ planar_box_euler_factor_triples m a b, (k c : ℤ) * ((c.1 : ℤ) + c.2.1 + c.2.2 - 1) := by
      apply Finset.sum_nonneg
      intro c hc
      have h1 : 0 ≤ (k c : ℤ) := Nat.cast_nonneg (k c)
      have h2 := planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_h_nonneg m a b c hc
      exact mul_nonneg h1 h2
    linarith
  rw [h_empty]
  exact Set.ncard_empty _

lemma planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_coeff_zero (d : ℤ) (hd : d < 3) (s : ℕ) :
    planar_box_euler_series_coeff 2 d s = 0 := by
  dsimp [planar_box_euler_series_coeff]
  have h1 : (if d = 4 ∧ s = 3 then Nat.totient 2 else 0) = 0 := by
    have : ¬ (d = 4 ∧ s = 3) := by
      rintro ⟨hd4, -⟩
      linarith
    rw [if_neg this]
  have h2 : (∑ ab ∈ planar_box_euler_triangles 2, planar_box_triangle_merger_count 2 ab.1 ab.2 d s) = 0 := by
    rw [planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_euler_triangles_two]
    rw [Finset.sum_singleton]
    apply planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_merger_count_zero
    change d < 1 * 3
    linarith
  rw [h1, h2, add_zero]

lemma planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_card_le_13 (S : Multiset (ℤ × ℤ))
    (hS_box : ∀ p ∈ S, p ∈ int_box_two 2)
    (hS_min : multiset_is_minimal_zero_sum S) :
    S.card ≤ 13 := by
  have hdc := radius_two_square_maximum_and_five_site_gap.1
  have hmem : (S.card : ℕ∞) ∈ {n : ℕ∞ | ∃ s, (∀ x ∈ s, x ∈ (↑(int_box_two 2) : Set (ℤ × ℤ))) ∧ multiset_is_minimal_zero_sum s ∧ ↑s.card = n} :=
    ⟨S, hS_box, hS_min, rfl⟩
  have hle : (S.card : ℕ∞) ≤ davenport_constant (↑(int_box_two 2) : Set (ℤ × ℤ)) :=
    le_sSup hmem
  rw [hdc] at hle
  exact WithTop.coe_le_coe.mp hle

lemma planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_atom_orbits_empty (d : ℤ) (hd : d < 3) (s : ℕ) :
    planar_box_atom_orbits 2 d s = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro o ho
  rcases ho with ⟨S, hS_box, hS_min, hcard, _hs, rfl⟩
  have hle := planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_card_le_13 S hS_box hS_min
  have hcard' : (S.card : ℤ) ≤ 13 := by exact_mod_cast hle
  norm_num at hcard
  linarith

/-- For m = 2 and deficit d < 3, no minimal zero-sum multisets exist, matching the vanishing of the Euler series coefficient. -/
theorem planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit
    (d : ℤ) (hd : d < 3) (s : ℕ) (hs : 3 ≤ s) :
    Set.ncard (planar_box_atom_orbits 2 d s) = planar_box_euler_series_coeff 2 d s := by
  have _ := hs
  rw [planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_atom_orbits_empty d hd s]
  rw [Set.ncard_empty]
  rw [planar_box_near_extremal_zero_sum_orbits_radius_two_below_deficit_coeff_zero d hd s]
