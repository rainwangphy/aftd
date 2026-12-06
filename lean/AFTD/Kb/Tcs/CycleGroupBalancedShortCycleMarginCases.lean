import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope

/-!
# cycle_group_balanced_short_cycle_margin_cases

Topic: graphs   Node: c001b2d79328

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The two displayed balanced short cycle parameter regions each fall either into the finite box or into the positive region of the two-group splice estimate. Each implication is uniform in its nonnegative integer gap parameters.
-/

open CycleGroupPoly
set_option maxHeartbeats 6000000

theorem cycle_group_balanced_short_cycle_margin_cases :
  (∀ (x y z : ℕ) (hg : 3 ≤ (z)) (ha : 1 ≤ ((x+z)+y)),
    ((z) ≤ 9 ∧ (2*(x+z)+y) ≤ 24) ∨
    positive true false true (z) ((x+z)+y) (2*(x+z)+y) (z) (z) 1 ((x+z)+y) (((2*(x+z)+y):ℚ)-((x+z)+y)-(z))) ∧
  (∀ (x y z : ℕ) (hg : 3 ≤ ((x+z)+z)) (ha : 1 ≤ ((x+z)+y)),
    (((x+z)+z) ≤ 9 ∧ (2*(x+z)+y) ≤ 24) ∨
    positive true false true ((x+z)+z) ((x+z)+y) (2*(x+z)+y) (x+z) ((x+z)+z) 1 ((x+z)+y) 0) := by
  constructor
  · intro x y z hg ha
    by_cases hc : 3 ≤ y ∧ 4 ≤ z
    · right
      obtain ⟨hy,hz⟩ := hc
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 5 ≤ x ∧ 3 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 9 ≤ y ∧ 3 ≤ z
    · right
      obtain ⟨hy,hz⟩ := hc
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 6 ≤ z
    · right
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    left; omega
  · intro x y z hg ha
    by_cases hc : 3 ≤ x ∧ 9 ≤ y
    · right
      obtain ⟨hx,hy⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 1 ≤ x ∧ 2 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 6 ≤ x
    · right
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 4 ≤ y ∧ 2 ≤ z
    · right
      obtain ⟨hy,hz⟩ := hc
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 1 ≤ x ∧ 10 ≤ y ∧ 1 ≤ z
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
    by_cases hc : 3 ≤ z
    · right
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    left; omega
