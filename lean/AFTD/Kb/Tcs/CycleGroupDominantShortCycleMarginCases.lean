import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope

/-!
# cycle_group_dominant_short_cycle_margin_cases

Topic: graphs   Node: e0b3a3aa0e8a

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The two displayed dominant short cycle parameter regions each fall either into the finite box or into the positive region of the two-group splice estimate. Each implication is uniform in its nonnegative integer gap parameters.
-/

open CycleGroupPoly
set_option maxHeartbeats 6000000

theorem cycle_group_dominant_short_cycle_margin_cases :
  (∀ (x y : ℕ) (hg : 3 ≤ (3)) (ha : 1 ≤ (x+3)),
    ((3) ≤ 9 ∧ (2*(x+3)+y) ≤ 24) ∨
    positive false true true (3) (x+3) (2*(x+3)+y) (3) (3) 1 (x+3) (((2*(x+3)+y):ℚ)-(x+3)-(3))) ∧
  (∀ (x y z : ℕ) (hg : 3 ≤ (z)) (ha : 1 ≤ (x+z)) (h4 : 4 ≤ (z)),
    ((z) ≤ 9 ∧ (2*(x+z)+y) ≤ 24) ∨
    positive false false true (z) (x+z) (2*(x+z)+y) (z) (z) 1 (x+z) (((2*(x+z)+y):ℚ)-(x+z)-(z))) := by
  constructor
  · intro x y hg ha
    by_cases hc : 5 ≤ y
    · right
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 8 ≤ x ∧ 1 ≤ y
    · right
      obtain ⟨hx,hy⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 10 ≤ x
    · right
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    left; omega
  · intro x y z hg ha h4
    by_cases hc : 5 ≤ y ∧ 4 ≤ z
    · right
      obtain ⟨hy,hz⟩ := hc
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 3 ≤ x ∧ 7 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 6 ≤ x ∧ 5 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 9 ≤ x ∧ 4 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 4 ≤ x ∧ 3 ≤ y ∧ 4 ≤ z
    · right
      obtain ⟨hx,hy,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 8 ≤ x ∧ 1 ≤ y ∧ 4 ≤ z
    · right
      obtain ⟨hx,hy,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 2 ≤ x ∧ 1 ≤ y ∧ 7 ≤ z
    · right
      obtain ⟨hx,hy,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 10 ≤ z
    · right
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    left; omega
