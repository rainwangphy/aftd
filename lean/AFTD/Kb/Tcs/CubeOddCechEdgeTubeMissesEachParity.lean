import AFTD.Prelude
import AFTD.Kb.Tcs.CubeOddCechEdgeTubeParityBall
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.C

/-!
# cube_odd_cech_edge_tube_misses_each_parity

Topic: combinatorics   Node: 1278ba3b195c

Provenance: helper lemma. Helper for cube_odd_cech_collapsible_two_pow_sub_two, related to arXiv:2212.05871 Question 7.4.

In an n-cube with n at least k+2, the union of radius-k balls around equal or adjacent centers misses a vertex of either prescribed coordinate-sum parity.
-/

open scoped BigOperators
namespace OddParity

theorem adjacent_edge_misses_parity (n k : ℕ) (hn : k+2 ≤ n)
    (u v : Fin n → Fin 2) (huv : hammingDist u v = 1) (ε : Fin 2) :
    ∃ x : Fin n → Fin 2, (∑ i, x i) = ε ∧
      k < hammingDist u x ∧ k < hammingDist v x := by
  let p := OddCechLower.opp u
  let q := OddCechLower.opp v
  have hpu : hammingDist p u = n := by
    have h := OddCechLower.opp_dist u u
    simpa [p] using h
  have hqv : hammingDist q v = n := by
    have h := OddCechLower.opp_dist v v
    simpa [q] using h
  have hpv : n ≤ hammingDist p v + 1 := by
    have h := hammingDist_triangle u v p
    rw [hammingDist_comm u p, hammingDist_comm v p, huv] at h
    omega
  have hqu : n ≤ hammingDist q u + 1 := by
    have h := hammingDist_triangle v u q
    rw [hammingDist_comm v q, hammingDist_comm u q, hammingDist_comm v u, huv] at h
    omega
  have hpq : hammingDist p q = 1 := by
    simpa [p,q] using (OddCechLower.opp_opp_dist u v).trans huv
  have hp := distance_parity n p q
  rw [hpq, one_smul] at hp
  have hall : ∀ a b c : Fin 2, a - b = 1 → a = c ∨ b = c := by decide
  rcases hall (∑ i, p i) (∑ i, q i) ε hp.symm with hpe | hqe
  · refine ⟨p,hpe,?_,?_⟩ <;> rw [hammingDist_comm] <;> omega
  · refine ⟨q,hqe,?_,?_⟩ <;> rw [hammingDist_comm] <;> omega

theorem cube_edge_tube_misses_each_parity (n k : ℕ) (hn : k+2 ≤ n)
    (u v : Fin n → Fin 2) (huv : hammingDist u v ≤ 1) (ε : Fin 2) :
    ∃ x : Fin n → Fin 2, (∑ i, x i) = ε ∧
      k < hammingDist u x ∧ k < hammingDist v x := by
  by_cases heq : u = v
  · subst v
    have hpos : 0 < n := by omega
    let w := OddCechLower.flp ⟨0,hpos⟩ u
    obtain ⟨x,hx,hux,_⟩ := adjacent_edge_misses_parity n k hn u w
      (OddCechLower.flp_dist ⟨0,hpos⟩ u) ε
    exact ⟨x,hx,hux,hux⟩
  · have hzero : hammingDist u v ≠ 0 := fun h => heq (hammingDist_eq_zero.mp h)
    apply adjacent_edge_misses_parity n k hn u v (by omega) ε

end OddParity

open scoped Classical in
theorem cube_odd_cech_edge_tube_misses_each_parity (n k : ℕ) (hn : k + 2 ≤ n) (u v : Fin n → Fin 2) (huv : hammingDist u v ≤ 1) (ε : Fin 2) : ∃ x : Fin n → Fin 2, (∑ i, x i) = ε ∧ k < hammingDist u x ∧ k < hammingDist v x := by
  exact OddParity.cube_edge_tube_misses_each_parity n k hn u v huv ε
