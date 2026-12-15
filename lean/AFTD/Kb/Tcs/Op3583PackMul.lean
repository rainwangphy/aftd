import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack

/-!
# op3583_pack_mul

Topic: combinatorics   Node: ffb99919dd28

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

Packings multiply, with addition of degree bounds and multiplication of values, codes and multiplicities.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_pack_mul {x y z v w : ℝ} {a b p m c d q n : ℕ}
    (h : op3583_pack x y z a b v p m) (h' : op3583_pack x y z c d w q n) :
    op3583_pack x y z (a+c) (b+d) (v*w) (p*q) (m*n) := by
  obtain ⟨ι,I,i,j,k,hi,hj,rfl,rfl,rfl⟩ := h
  obtain ⟨σ,J,u,t,r,hu,ht,rfl,rfl,rfl⟩ := h'
  refine ⟨ι × σ,inferInstance,fun l => i l.1 + u l.2,fun l => j l.1 + t l.2,
    fun l => k l.1 + r l.2,fun l => Nat.add_le_add (hi _) (hu _),
    fun l => Nat.add_le_add (hj _) (ht _),?_,?_,(Fintype.card_prod ι σ).symm⟩
  · rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    simp only [pow_add]
    ring
  · rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    rw [← pow_add]
    congr 1
    dsimp only
    omega
