import AFTD.Prelude

/-!
# dyadic_cube_shift_diff

Topic: combinatorics   Node: f21daf6ce872

Provenance: helper lemma. OP-1987, IN-3655. Projective three-cubes in arXiv:1810.01225, Conjecture 5.1, and arXiv:2611.23559, Proposition 2. Whole-group shift argument developed after experiment 95684 on missing progression steps.

In a finite abelian group let A be three-cube-free with density above five eighths. Suppose every t in A has at most three eighths of the group in A ∩ (A−t). If S consists of zero and both signs of 3d for d,2d in A, then S−S avoids A.
-/

namespace DyadShift

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def miss (A : Finset G) (t z : G) : ℕ := if z ∈ A ∧ z + t ∉ A then 1 else 0

def mass (A : Finset G) (z : G) : ℕ := if z ∈ A then 1 else 0

omit [AddCommGroup G] in
lemma total (A : Finset G) : (∑ z : G, mass A z) = A.card := by
  unfold mass
  rw [← Finset.sum_filter]
  simp

lemma translate (A : Finset G) (a : G) : (∑ z : G, mass A (z+a)) = A.card := by
  rw [← total A]
  exact Equiv.sum_comp (Equiv.addRight a) (mass A)

lemma boundary (A : Finset G) (u : G)
    (forb : ∀ z : G, z ∈ A → z + u ∈ A → z + (u+u) ∉ A) :
    3*A.card + (∑ z : G, miss A (u+u+u) z) ≤ 2 * Fintype.card G := by
  have pt (z : G) : mass A (z+u) + mass A (z+(u+u)) + mass A (z+(u+u+u)) +
      miss A (u+u+u) z ≤ 2 := by
    have a := forb z
    have b := forb (z+u)
    rw [add_assoc z u u, show z+u+(u+u) = z+(u+u+u) by abel] at b
    unfold mass miss
    split_ifs <;> grind
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => pt z)
  simp only [Finset.sum_add_distrib, translate, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at sum
  omega

lemma near (A : Finset G) (x y : G) :
    A.card ≤ (A.filter fun u => u + (x-y) ∈ A).card +
      (∑ z : G, miss A x z) + (∑ z : G, miss A y z) := by
  let B := A.filter fun u => u + (x-y) ∈ A
  have pt (z : G) : mass A z ≤ mass B (z+y) + miss A x z + miss A y z := by
    have e : z+y+(x-y) = z+x := by abel
    simp only [mass,miss,B,Finset.mem_filter,e]
    split_ifs <;> grind
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => pt z)
  rw [total, Finset.sum_add_distrib, Finset.sum_add_distrib, translate] at sum
  exact sum

end DyadShift

open DyadShift

theorem dyadic_cube_shift_diff (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G)
    (h : ∀ x y z : G, x ∈ A → y ∈ A → z ∈ A →
      x + y ∈ A → x + z ∈ A → y + z ∈ A → x + y + z ∉ A)
    (size : 5 * Fintype.card G < 8 * A.card)
    (link : ∀ t ∈ A, 8 * (A.filter fun u => u + t ∈ A).card ≤ 3 * Fintype.card G) :
    let T := (A.filter fun u => u+u ∈ A).image fun u => u+u+u
    let S := insert 0 (T ∪ T.image (fun u => -u))
    ∀ x ∈ S, ∀ y ∈ S, x-y ∉ A := by
  intro T S
  have forbid (u : G) (hu : u ∈ A.filter fun u => u+u ∈ A)
      (z : G) (hz : z ∈ A) (hzu : z + u ∈ A) : z + (u+u) ∉ A := by
    obtain ⟨hu,huu⟩ := Finset.mem_filter.mp hu
    have hir : u+z ∈ A := by rwa [add_comm]
    simpa only [add_comm (u+u) z] using h u u z hu hu hz huu hir hir
  have small (x : G) (hx : x ∈ S) :
      8 * (∑ z : G, miss A x z) < Fintype.card G := by
    rcases Finset.mem_insert.mp hx with rfl|hi
    · have card := Finset.card_le_univ A
      have z : ∀ y : G, miss A 0 y = 0 := by intro y; simp [miss]
      simp only [z,Finset.sum_const_zero,mul_zero]
      omega
    rcases Finset.mem_union.mp hi with pos|neg
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp pos
      have hb := boundary A u (forbid u hu)
      omega
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp neg
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      have rev (z : G) (hz : z ∈ A) (hzu : z + -u ∈ A) (hzuu : z + (-u + -u) ∈ A) : False := by
        apply forbid u hu _ hzuu
        · rwa [show z + (-u + -u) + u = z + -u by abel]
        · rwa [show z + (-u + -u) + (u+u) = z by abel]
      have hb := boundary A (-u) rev
      rw [show -(u+u+u) = -u + -u + -u by abel]
      omega
  intro x hx y hy bad
  have a := small x hx
  have b := small y hy
  have c := near A x y
  have d := link _ bad
  omega
