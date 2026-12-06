import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope

/-!
# cycle_group_dominant_sparse_margin_cases

Topic: graphs   Node: 13b7461f8ad6

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The two displayed dominant sparse parameter regions each fall either into the finite box or into the positive region of the two-group splice estimate. Each implication is uniform in its nonnegative integer gap parameters.
-/

open CycleGroupPoly
set_option maxHeartbeats 6000000

theorem cycle_group_dominant_sparse_margin_cases :
  (∀ (x y z : ℕ) (hg : 3 ≤ (x+z)) (ha : 1 ≤ x),
    ((x+z) ≤ 9 ∧ (2*x+(y+z)) ≤ 24) ∨
    positive false false true (x+z) x (2*x+(y+z)) (x+z) (x+z) 1 x (((2*x+(y+z)):ℚ)-x-(x+z))) ∧
  (∀ (x y z : ℕ) (hg : 3 ≤ ((x+z)+y+z)) (ha : 1 ≤ (x+z)),
    (((x+z)+y+z) ≤ 9 ∧ (2*(x+z)+y) ≤ 24) ∨
    positive false false true ((x+z)+y+z) (x+z) (2*(x+z)+y) ((x+z)+y) ((x+z)+y+z) 1 (x+z) 0) := by
  constructor
  · intro x y z hg ha
    by_cases hc : 1 ≤ x ∧ 8 ≤ y ∧ 1 ≤ z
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
    by_cases hc : 3 ≤ x ∧ 6 ≤ y
    · right
      obtain ⟨hx,hy⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 3 ≤ x ∧ 3 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 8 ≤ x ∧ 1 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 1 ≤ x ∧ 6 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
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
  · intro x y z hg ha
    by_cases hc : 1 ≤ x ∧ 3 ≤ y
    · right
      obtain ⟨hx,hy⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 1 ≤ y ∧ 2 ≤ z
    · right
      obtain ⟨hy,hz⟩ := hc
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
    by_cases hc : 5 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z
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
    by_cases hc : 10 ≤ x
    · right
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hc
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 8 ≤ x ∧ 1 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 5 ≤ x ∧ 2 ≤ z
    · right
      obtain ⟨hx,hz⟩ := hc
      obtain ⟨ux,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    by_cases hc : 3 ≤ y ∧ 1 ≤ z
    · right
      obtain ⟨hy,hz⟩ := hc
      obtain ⟨uy,rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨uz,rfl⟩ := Nat.exists_eq_add_of_le hz
      constructor
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
      · left
        simp only [difference,numerator,path3,moment6,mixed3,cube,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring_nf <;> positivity
    left; omega
