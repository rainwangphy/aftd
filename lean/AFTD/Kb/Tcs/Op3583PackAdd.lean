import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack

/-!
# op3583_pack_add

Topic: combinatorics   Node: 1541f9662246

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

Packings add, with the maximum of each degree bound and addition of values, codes and multiplicities.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_pack_add {x y z v w : ℝ} {a b p m c d q n : ℕ}
    (h : op3583_pack x y z a b v p m) (h' : op3583_pack x y z c d w q n) :
    op3583_pack x y z (max a c) (max b d) (v+w) (p+q) (m+n) := by
  obtain ⟨ι,I,i,j,k,hi,hj,rfl,rfl,rfl⟩ := h
  obtain ⟨σ,J,u,t,r,hu,ht,rfl,rfl,rfl⟩ := h'
  refine ⟨ι ⊕ σ,inferInstance,Sum.elim i u,Sum.elim j t,Sum.elim k r,?_,?_,?_⟩
  · rintro (l|l)
    · exact (hi l).trans (le_max_left _ _)
    · exact (hu l).trans (le_max_right _ _)
  · rintro (l|l)
    · exact (hj l).trans (le_max_left _ _)
    · exact (ht l).trans (le_max_right _ _)
  simp [Fintype.sum_sum_type]
