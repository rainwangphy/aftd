import AFTD.Prelude
import AFTD.Kb.NumberTheory.SquareTriangleEnvelopeValues
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# op_3851_radius_four_triangle_envelope

Topic: elementary_number_theory   Node: 710521dc02f5

Provenance: original. Related work: arXiv:2610.16562

For radius m = 4 and every integer L between 50 and 61 inclusive, the least value of the triangle envelope is exactly L - 33.
-/

def op_3851_radius_four_triangle_envelope_box_list : List (ℤ × ℤ) :=
  let r : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
  r.flatMap (fun x => r.map (fun y => (x, y)))

def op_3851_radius_four_triangle_envelope_check_fast : Bool :=
  op_3851_radius_four_triangle_envelope_box_list.all fun a =>
    op_3851_radius_four_triangle_envelope_box_list.all fun b =>
      let C := a.1 * b.2 - a.2 * b.1
      if C > 0 then
        op_3851_radius_four_triangle_envelope_box_list.all fun c =>
          let B := c.1 * a.2 - c.2 * a.1
          if B > 0 then
            let A := b.1 * c.2 - b.2 * c.1
            if A > 0 then
              let D := A + B + C
              let M := max A (max B C)
              if D - M > 33 then
                let g := ((A.natAbs.gcd B.natAbs).gcd C.natAbs)
                g != 1
              else true
            else true
          else true
      else true

theorem op_3851_radius_four_triangle_envelope_fast_decide :
    op_3851_radius_four_triangle_envelope_check_fast = true := by
  decide

lemma op_3851_radius_four_triangle_envelope_mem_box_list (p : ℤ × ℤ) (hp : p ∈ int_box_two 4) :
    p ∈ op_3851_radius_four_triangle_envelope_box_list := by
  dsimp [int_box_two] at hp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  dsimp [op_3851_radius_four_triangle_envelope_box_list]
  rw [List.mem_flatMap]
  refine ⟨p.1, ?_, ?_⟩
  · revert h1 h2
    generalize p.1 = x
    intro h1 h2
    interval_cases x <;> decide
  · rw [List.mem_map]
    refine ⟨p.2, ?_, rfl⟩
    revert h3 h4
    generalize p.2 = y
    intro h3 h4
    interval_cases y <;> decide

lemma op_3851_radius_four_triangle_envelope_bound_of_mem (a b c : ℤ × ℤ)
    (ha : a ∈ op_3851_radius_four_triangle_envelope_box_list)
    (hb : b ∈ op_3851_radius_four_triangle_envelope_box_list)
    (hc : c ∈ op_3851_radius_four_triangle_envelope_box_list)
    (hC : 0 < davenport_det a b) (hB : 0 < davenport_det c a) (hA : 0 < davenport_det b c)
    (hg : davenport_triangle_weight a b c = 1) :
    davenport_det b c + davenport_det c a + davenport_det a b -
      max (davenport_det b c) (max (davenport_det c a) (davenport_det a b)) ≤ 33 := by
  have H := op_3851_radius_four_triangle_envelope_fast_decide
  dsimp [op_3851_radius_four_triangle_envelope_check_fast] at H
  rw [List.all_eq_true] at H
  have Ha := H a ha
  rw [List.all_eq_true] at Ha
  have Hab := Ha b hb
  have hC' : davenport_det a b = a.1 * b.2 - a.2 * b.1 := rfl
  rw [← hC'] at Hab
  rw [if_pos hC] at Hab
  rw [List.all_eq_true] at Hab
  have Habc := Hab c hc
  have hB' : davenport_det c a = c.1 * a.2 - c.2 * a.1 := rfl
  have hA' : davenport_det b c = b.1 * c.2 - b.2 * c.1 := rfl
  rw [← hB', ← hA'] at Habc
  rw [if_pos hB, if_pos hA] at Habc
  revert Habc
  have hg' : (((davenport_det b c).natAbs.gcd (davenport_det c a).natAbs).gcd (davenport_det a b).natAbs) =
      davenport_triangle_weight a b c := rfl
  split_ifs with h_if
  · intro h
    rw [hg', hg] at h
    have h2 : ((1 : ℕ) != 1) = false := by decide
    rw [h2] at h
    cases h
  · intro _
    omega

/-- For radius m = 4 and 50 <= L <= 61, the triangle envelope minimum is exactly L - 33. -/
theorem op_3851_radius_four_triangle_envelope (L : ℕ) (hL1 : 50 ≤ L) (hL2 : L ≤ 61) :
    IsLeast (square_triangle_envelope_values 4 L) (L - 33 : ℤ) := by
  constructor
  · refine ⟨(-4, -4), ?_, (4, -3), ?_, (-1, 4), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [int_box_two]
    · simp [int_box_two]
    · simp [int_box_two]
    · simp [davenport_det]
    · simp [davenport_det]
    · simp [davenport_det]
    · simp [davenport_triangle_weight, davenport_det]
    · simp only [davenport_det]
      omega
    · simp only [davenport_det]
      omega
  · rintro x ⟨a, ha, b, hb, c, hc, hA, hB, hC, hg, hD, rfl⟩
    have ha' := op_3851_radius_four_triangle_envelope_mem_box_list a ha
    have hb' := op_3851_radius_four_triangle_envelope_mem_box_list b hb
    have hc' := op_3851_radius_four_triangle_envelope_mem_box_list c hc
    have h_bound := op_3851_radius_four_triangle_envelope_bound_of_mem a b c ha' hb' hc' hC hB hA hg
    omega
