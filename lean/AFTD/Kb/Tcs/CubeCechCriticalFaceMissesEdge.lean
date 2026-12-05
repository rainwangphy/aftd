import AFTD.Prelude
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_critical_face_misses_edge

Topic: combinatorics   Node: 811561c12780

Provenance: helper lemma. Proposed independent boundary retracts for odd-scale cube Čech complexes, OP-2862; arXiv:2212.05871 and arXiv:2309.06222 for context; experiment 48711.

On the binary m-cube at scale 2m−3, for m at least two, a finite vertex set is a Čech face if and only if it misses both endpoints of some cube edge.
-/

open OddCechLower Finset

theorem cube_cech_critical_face_misses_edge (m : ℕ) (hm : 2 ≤ m) (F : Finset (Fin m → Fin 2)) :
    F ∈ cube_cech_faces m (2*m-3) ↔
      ∃ u v : Fin m → Fin 2, hammingDist u v = 1 ∧ u ∉ F ∧ v ∉ F := by
  classical
  have hpar : (2*m-3)%2 = 1 := by omega
  have hrad : (2*m-3)/2 = m-2 := by omega
  simp only [cube_cech_faces, mem_filter, mem_powerset, subset_univ, true_and, hpar, hrad]
  have ht (x y : Fin m → Fin 2) : y ∈ hamming_ball (m-2) x ↔ hammingDist x y ≤ m-2 := by
    simp [hamming_ball]
  constructor
  · rintro ⟨x,y,hxy,hF⟩
    obtain ⟨v, hv, hsub⟩ : ∃ v, hammingDist x v = 1 ∧ F ⊆ hamming_ball (m-2) x ∪ hamming_ball (m-2) v := by
      by_cases h : x = y
      · subst y
        have hx : F ⊆ hamming_ball (m-2) x := by simpa using hF
        exact ⟨flp ⟨0, by omega⟩ x, flp_dist _ _, hx.trans subset_union_left⟩
      · have hz : hammingDist x y ≠ 0 := fun he => h (hammingDist_eq_zero.mp he)
        exact ⟨y, by omega, hF⟩
    have outside (z : Fin m → Fin 2) (hx : hammingDist z x ≤ 1)
        (hy : hammingDist z v ≤ 1) : opp z ∉ F := by
      intro hz
      have h1 := opp_dist z x
      have h2 := opp_dist z v
      rw [hammingDist_comm (opp z) x] at h1
      rw [hammingDist_comm (opp z) v] at h2
      rcases mem_union.mp (hsub hz) with h | h
      · have := (ht _ _).mp h
        omega
      · have := (ht _ _).mp h
        omega
    exact ⟨opp x, opp v, (opp_opp_dist x v).trans hv, outside x (by simp) hv.le,
      outside v (by simpa only [hammingDist_comm v x] using hv.le) (by simp)⟩
  · rintro ⟨u,v,huv,hu,hv⟩
    refine ⟨opp u, opp v, ((opp_opp_dist u v).trans huv).le, ?_⟩
    intro w hw
    rw [mem_union, ht, ht]
    by_contra! h
    have u0 : hammingDist u w ≠ 0 := fun he => hu ((hammingDist_eq_zero.mp he).symm ▸ hw)
    have v0 : hammingDist v w ≠ 0 := fun he => hv ((hammingDist_eq_zero.mp he).symm ▸ hw)
    have h1 := opp_dist u w
    have h2 := opp_dist v w
    obtain ⟨i, hi⟩ := eq_flp_of_dist_one u v huv
    obtain ⟨j, hj⟩ := eq_flp_of_dist_one u w (by omega)
    obtain ⟨l, hl⟩ := eq_flp_of_dist_one v w (by omega)
    let c := fun _ : Fin m => (1 : ZMod 2)
    have hd (x : ZMod 2) : x + x = 0 := by revert x; decide
    have p1 := syn_flp hd c j u
    have p2 := syn_flp hd c l v
    have p3 := syn_flp hd c i u
    rw [← hj] at p1
    rw [← hi] at p3
    rw [← hl, p3, p1] at p2
    exact (by decide : ∀ t : ZMod 2, t + 1 ≠ t + 1 + 1) _ p2
