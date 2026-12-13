import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarBoxAtomOrbits
import AFTD.Kb.NumberTheory.PlanarBoxEulerSeriesCoeff
import AFTD.Kb.NumberTheory.RadiusTwoSquareMaximumAndFiveSiteGap
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequence
import AFTD.Kb.NumberTheory.PlanarBoxTriangleMergerCount
import AFTD.Kb.NumberTheory.PlanarBoxEulerTriangles
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetSquareOrbit
import AFTD.Kb.NumberTheory.DavenportConstant
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdTwo
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequenceProperties
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntSquareSymmetry
import AFTD.Kb.NumberTheory.PlanarBoxEulerFactorTriples
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd

/-!
# planar_box_near_extremal_zero_sum_orbits_radius_two_d_three

Topic: elementary_number_theory   Node: 3cc42c8c9f05

Provenance: formalization of a published result. Source: arXiv:2610.16562

For m = 2, d = 3, and s = 3, Set.ncard (planar_box_atom_orbits 2 3 3) = planar_box_euler_series_coeff 2 3 3.
-/

private lemma planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_comp
    (e₁ e₂ e₁' e₂' : ℤˣ) (sw tw : Bool) :
    ∃ (g₁ g₂ : ℤˣ) (uw : Bool),
      (int_square_symmetry e₁ e₂ sw) ∘ (int_square_symmetry e₁' e₂' tw)
        = int_square_symmetry g₁ g₂ uw := by
  cases sw <;> cases tw
  · exact ⟨e₁ * e₁', e₂ * e₂', false, by funext v; simp [int_square_symmetry, mul_assoc]⟩
  · exact ⟨e₁ * e₁', e₂ * e₂', true, by funext v; simp [int_square_symmetry, mul_assoc]⟩
  · exact ⟨e₁ * e₂', e₂ * e₁', true, by funext v; simp [int_square_symmetry, mul_comm, mul_left_comm]⟩
  · exact ⟨e₁ * e₂', e₂ * e₁', false, by funext v; simp [int_square_symmetry, mul_comm, mul_left_comm]⟩

private lemma planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_inv
    (e f : ℤˣ) (sw : Bool) :
    ∃ (e' f' : ℤˣ) (sw' : Bool),
      (int_square_symmetry e' f' sw') ∘ (int_square_symmetry e f sw) = id := by
  have key : ∀ (u : ℤˣ) (x : ℤ), (↑u : ℤ) * (↑u * x) = x := by
    intro u x
    have h : (↑u : ℤ) * ↑u = 1 := by rw [← Units.val_mul]; exact Int.units_coe_mul_self u
    rw [← mul_assoc, h, one_mul]
  cases sw
  · exact ⟨e⁻¹, f⁻¹, false, by funext v; simp [int_square_symmetry, Function.comp_apply, key]⟩
  · exact ⟨f⁻¹, e⁻¹, true, by funext v; simp [int_square_symmetry, Function.comp_apply, key]⟩

private lemma planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_orbit_map
    (S : Multiset (ℤ × ℤ)) (e f : ℤˣ) (sw : Bool) :
    multiset_square_orbit (Multiset.map (int_square_symmetry e f sw) S) = multiset_square_orbit S := by
  have hmem : ∀ (T z : Multiset (ℤ × ℤ)),
      z ∈ multiset_square_orbit T ↔
        ∃ (e f : ℤˣ) (sw : Bool), Multiset.map (int_square_symmetry e f sw) T = z := by
    intro T z
    simp only [multiset_square_orbit, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e,f,sw⟩, h⟩; exact ⟨e,f,sw,h⟩
    · rintro ⟨e,f,sw,h⟩; exact ⟨(e,f,sw), h⟩
  apply Finset.ext
  intro z
  rw [hmem, hmem]
  constructor
  · rintro ⟨e', f', sw', h⟩
    rw [Multiset.map_map] at h
    obtain ⟨g₁, g₂, uw, hcomp⟩ := planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_comp e' f' e f sw' sw
    refine ⟨g₁, g₂, uw, ?_⟩
    rw [← hcomp]
    exact h
  · rintro ⟨e', f', sw', h⟩
    obtain ⟨e'', f'', sw'', hinv⟩ := planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_inv e f sw
    have hS : Multiset.map (int_square_symmetry e'' f'' sw'') (Multiset.map (int_square_symmetry e f sw) S) = S := by
      rw [Multiset.map_map, hinv, Multiset.map_id]
    obtain ⟨g₁, g₂, uw, hcomp⟩ := planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_comp e' f' e'' f'' sw' sw''
    refine ⟨g₁, g₂, uw, ?_⟩
    rw [← hcomp, ← Multiset.map_map, hS]
    exact h

/-- For m = 2, the unique maximal orbit at d = 3 with support 3 matches the Euler product coefficient 1. -/
theorem planar_box_near_extremal_zero_sum_orbits_radius_two_d_three :
    Set.ncard (planar_box_atom_orbits 2 3 3) = planar_box_euler_series_coeff 2 3 3 := by
  have horbit : Set.ncard (planar_box_atom_orbits 2 3 3) = 1 := by
    let E : Multiset (ℤ × ℤ) := davenport_box_extremal_sequence 2
    obtain ⟨hmin, hbox, hcard⟩ := davenport_box_extremal_sequence_properties 2 (by norm_num : 2 ≤ 2)
    have hsupp : E.toFinset.card = 3 := by
      dsimp only [E]
      rw [show davenport_box_extremal_sequence 2 =
        (Multiset.replicate 5 ((2,2) : ℤ×ℤ) + Multiset.replicate 2 (-2,1) + Multiset.replicate 6 (-1,-2)) by
          rw [davenport_box_extremal_sequence, nat_least_prime_not_dvd_two]; norm_num]
      decide
    have hcard13 : E.card = 13 := by
      dsimp only [E]
      rw [hcard, nat_least_prime_not_dvd_two]
      norm_num
    have hmem : multiset_square_orbit E ∈ planar_box_atom_orbits 2 3 3 := by
      refine ⟨E, hbox, hmin, ?_, hsupp, rfl⟩
      rw [hcard13]
      norm_num
    have huniq : ∀ o ∈ planar_box_atom_orbits 2 3 3, o = multiset_square_orbit E := by
      intro o ho
      obtain ⟨S, hSbox, hSmin, hScard, hSsupp, ho⟩ := ho
      have hS13 : S.card = 13 := by
        have h : (↑S.card : ℤ) = 13 := by rw [hScard]; norm_num
        exact_mod_cast h
      obtain ⟨e, f, sw, hS⟩ := radius_two_square_maximum_and_five_site_gap.2.1 S hSbox hSmin hS13
      rw [ho, hS]
      exact planar_box_near_extremal_zero_sum_orbits_radius_two_d_three_orbit_map E e f sw
    have hset : planar_box_atom_orbits 2 3 3 = {multiset_square_orbit E} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩
    rw [hset, Set.ncard_singleton]
  have heuler : planar_box_euler_series_coeff 2 3 3 = 1 := by
    rw [planar_box_euler_series_coeff]
    rw [if_neg (by norm_num : ¬ ((3:ℤ) = 2 * ↑(2:ℕ) ∧ (3:ℕ) = 3))]
    rw [show planar_box_euler_triangles 2 = {(1,3)} from by decide, Finset.sum_singleton]
    rw [planar_box_triangle_merger_count]
    rw [show planar_box_euler_factor_triples 2 1 3 = {(1,0,1)} from by decide]
    rw [Nat.zero_add, Set.ncard_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    apply Set.ext
    intro k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsupp, hcard, hsum⟩
      funext c
      have hc0 : {c ∈ ({(1,0,1)} : Finset (ℕ×ℕ×ℕ)) | k c ≠ 0}.card = 0 := by omega
      have hempty := Finset.card_eq_zero.mp hc0
      have : k c = 0 := by
        by_contra hne
        have h1 : c ∈ {(1,0,1)} := hsupp c hne
        have h2 : c ∈ ({c ∈ ({(1,0,1)} : Finset (ℕ×ℕ×ℕ)) | k c ≠ 0}) := by
          simp [h1, hne]
        rw [hempty] at h2
        simp at h2
      exact this
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · intro c hc; simp at hc
      · simp
      · norm_num
  rw [horbit, heuler]
