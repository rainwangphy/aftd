import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryCodeParityClassAvoidsOddDist
import AFTD.Kb.Tcs.C

/-!
# cube_odd_cech_edge_tube_parity_ball

Topic: combinatorics   Node: a3ec189bf725

Provenance: helper lemma. Helper for cube_odd_cech_collapsible_two_pow_sub_two, related to arXiv:2212.05871 Question 7.4.

For two equal or adjacent binary cube vertices and either coordinate-sum parity class, the union of their radius-k balls restricts to one of the two balls on that class.
-/

open scoped BigOperators

namespace OddParity

lemma distance_parity (n : ℕ) (x y : Fin n → Fin 2) :
    hammingDist x y • (1 : Fin 2) = (∑ i, x i) - (∑ i, y i) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [binary_code_parity_class_avoids_odd_dist_sub_eq_ite]
  unfold hammingDist
  rw [← Finset.sum_filter, Finset.sum_const]

lemma one_more_not_same (k : ℕ) : (k+1) • (1 : Fin 2) ≠ k • (1 : Fin 2) := by
  rw [add_smul, one_smul]
  have hh : ∀ z : Fin 2, z + 1 ≠ z := by decide
  exact hh _

lemma aligned_ball (n k : ℕ) (a b : Fin n → Fin 2) (ε : Fin 2)
    (hab : hammingDist a b ≤ 1)
    (halign : (∑ i, a i) - ε = k • (1 : Fin 2)) :
    ∀ x : Fin n → Fin 2, (∑ i, x i) = ε →
      (hammingDist a x ≤ k ∨ hammingDist b x ≤ k ↔ hammingDist a x ≤ k) := by
  intro x hx
  constructor
  · intro hh
    rcases hh with ha | hb
    · exact ha
    · by_contra ha
      have htri := hammingDist_triangle a b x
      have he : hammingDist a x = k+1 := by omega
      have hp := distance_parity n a x
      rw [hx, halign, he] at hp
      exact one_more_not_same k hp
  · intro h
    exact Or.inl h

theorem cube_edge_tube_parity_ball (n k : ℕ) (u v : Fin n → Fin 2)
    (huv : hammingDist u v ≤ 1) (ε : Fin 2) :
    ∃ a : Fin n → Fin 2, (a = u ∨ a = v) ∧ ∀ x : Fin n → Fin 2,
      (∑ i, x i) = ε →
        (hammingDist u x ≤ k ∨ hammingDist v x ≤ k ↔ hammingDist a x ≤ k) := by
  by_cases heq : u = v
  · subst v
    exact ⟨u, Or.inl rfl, fun x _ => by simp⟩
  · have hzero : hammingDist u v ≠ 0 := fun h => heq (hammingDist_eq_zero.mp h)
    have hd : hammingDist u v = 1 := by omega
    have hp := distance_parity n u v
    rw [hd, one_smul] at hp
    have hall : ∀ a b c z : Fin 2, a - b = 1 → a - c = z ∨ b - c = z := by decide
    rcases hall (∑ i, u i) (∑ i, v i) ε (k • (1 : Fin 2)) hp.symm with hu | hv
    · exact ⟨u, Or.inl rfl, aligned_ball n k u v ε huv hu⟩
    · refine ⟨v, Or.inr rfl, ?_⟩
      intro x hx
      have hh := aligned_ball n k v u ε (by simpa [hammingDist_comm] using huv) hv x hx
      simpa [or_comm] using hh

end OddParity

open scoped Classical in
theorem cube_odd_cech_edge_tube_parity_ball (n k : ℕ) (u v : Fin n → Fin 2) (huv : hammingDist u v ≤ 1) (ε : Fin 2) : ∃ a : Fin n → Fin 2, (a = u ∨ a = v) ∧ ∀ x : Fin n → Fin 2, (∑ i, x i) = ε → (hammingDist u x ≤ k ∨ hammingDist v x ≤ k ↔ hammingDist a x ≤ k) := by
  exact OddParity.cube_edge_tube_parity_ball n k u v huv ε
