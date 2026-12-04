import AFTD.Prelude
import AFTD.Kb.Tcs.CubeOddCechEdgeTubeParityBall

/-!
# cube_cech_odd_edge_parity_reset_bounds

Topic: combinatorics   Node: fc64cbec5bc8

Provenance: helper lemma. Auxiliary edge-tube estimate for OP-2957, arXiv:2212.05871, Question 7.5.

For an edge tube of radius k in a binary cube, reset one coordinate first on even-parity vertices and then on odd-parity vertices. For each of the two moves, there is a center whose radius-(k+1) ball contains both images of every vertex in the original tube.
-/

open scoped BigOperators
open Finset
namespace CechParityScratch

variable {n : ℕ}
abbrev Word := Fin n → Fin 2

def reset (i : Fin n) (x : (Word (n := n))) : (Word (n := n)) := fun j => if j = i then 0 else x j

def half (i : Fin n) (x : (Word (n := n))) : (Word (n := n)) :=
  if (∑ j, x j) = 0 then reset i x else x

lemma reset_lipschitz (i : Fin n) (x y : (Word (n := n))) :
    hammingDist (reset i x) (reset i y) ≤ hammingDist x y := by
  classical
  unfold hammingDist
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_cases h : j = i
  · simp [reset, h] at hj
  · simpa [reset, h] using hj

lemma reset_distance (i : Fin n) (x : (Word (n := n))) : hammingDist x (reset i x) ≤ 1 := by
  classical
  unfold hammingDist
  calc
    (Finset.univ.filter fun j => x j ≠ reset i x j).card ≤ ({i} : Finset (Fin n)).card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      by_contra h
      simp [reset, h] at hj
    _ = 1 := by simp

lemma endpoint_bound (u v a x : (Word (n := n))) (k : ℕ)
    (huv : hammingDist u v ≤ 1) (ha : a = u ∨ a = v)
    (hx : hammingDist u x ≤ k ∨ hammingDist v x ≤ k) :
    hammingDist a x ≤ k + 1 := by
  have hrev : hammingDist v u ≤ 1 := by simpa [hammingDist_comm] using huv
  rcases ha with ha | ha
  · rw [ha]
    rcases hx with hx | hx
    · omega
    · have h := hammingDist_triangle u v x
      omega
  · rw [ha]
    rcases hx with hx | hx
    · have h := hammingDist_triangle v u x
      omega
    · omega

lemma first_half (k : ℕ) (i : Fin n) (u v : (Word (n := n))) (huv : hammingDist u v ≤ 1) :
    ∃ a : (Word (n := n)), ∀ x : (Word (n := n)), (hammingDist u x ≤ k ∨ hammingDist v x ≤ k) →
      hammingDist a x ≤ k + 1 ∧ hammingDist a (half i x) ≤ k + 1 := by
  classical
  obtain ⟨a, ha, haball⟩ := cube_odd_cech_edge_tube_parity_ball n k u v huv 0
  refine ⟨a, ?_⟩
  intro x hx
  have hb := endpoint_bound u v a x k huv ha hx
  refine ⟨hb, ?_⟩
  by_cases hpar : (∑ j, x j) = 0
  · have hnear := (haball x hpar).mp hx
    have htri := hammingDist_triangle a x (reset i x)
    have hmove := reset_distance i x
    simp only [half, if_pos hpar]
    omega
  · simpa [half, hpar] using hb

lemma second_half (k : ℕ) (i : Fin n) (u v : (Word (n := n))) (huv : hammingDist u v ≤ 1) :
    ∃ a : (Word (n := n)), ∀ x : (Word (n := n)), (hammingDist u x ≤ k ∨ hammingDist v x ≤ k) →
      hammingDist a (half i x) ≤ k + 1 ∧ hammingDist a (reset i x) ≤ k + 1 := by
  classical
  obtain ⟨a, ha, haball⟩ := cube_odd_cech_edge_tube_parity_ball n k u v huv 1
  refine ⟨reset i a, ?_⟩
  intro x hx
  have hb := endpoint_bound u v a x k huv ha hx
  have hreset : hammingDist (reset i a) (reset i x) ≤ k + 1 :=
    (reset_lipschitz i a x).trans hb
  refine ⟨?_, hreset⟩
  by_cases hpar : (∑ j, x j) = 0
  · simpa [half, hpar] using hreset
  · have other : ∀ z : Fin 2, z ≠ 0 → z = 1 := by
      intro z hz
      fin_cases z <;> simp_all
    have hone : (∑ j, x j) = 1 := other _ hpar
    have hnear := (haball x hone).mp hx
    have htri := hammingDist_triangle (reset i a) a x
    have hmove := reset_distance i a
    rw [hammingDist_comm a (reset i a)] at hmove
    simp only [half, if_neg hpar]
    omega
end CechParityScratch

open scoped BigOperators in
theorem cube_cech_odd_edge_parity_reset_bounds (n k : ℕ) (i : Fin n) (u v : Fin n → Fin 2) (huv : hammingDist u v ≤ 1) :
    let P : (Fin n → Fin 2) → (Fin n → Fin 2) := fun x j => if j = i then 0 else x j
    let H : (Fin n → Fin 2) → (Fin n → Fin 2) := fun x => if (∑ j, x j) = 0 then P x else x
    ∃ a b : Fin n → Fin 2, ∀ x : Fin n → Fin 2,
      (hammingDist u x ≤ k ∨ hammingDist v x ≤ k) →
        hammingDist a x ≤ k + 1 ∧ hammingDist a (H x) ≤ k + 1 ∧
        hammingDist b (H x) ≤ k + 1 ∧ hammingDist b (P x) ≤ k + 1 := by
  obtain ⟨a, ha⟩ := CechParityScratch.first_half k i u v huv
  obtain ⟨b, hb⟩ := CechParityScratch.second_half k i u v huv
  refine ⟨a, b, ?_⟩
  intro x hx
  have h1 := ha x hx
  have h2 := hb x hx
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
