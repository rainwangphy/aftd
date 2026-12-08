import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.PlanarThreeBlockSignedAreaIdentity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# planar_three_block_capacity_implies_triangle

Topic: elementary_number_theory   Node: f34fa468d3f0

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

If the determinant of two block sums covers the product of the three block lengths, one triangle with one point from each block has signed doubled area at least the sequence length.
-/

theorem planar_three_block_capacity_implies_triangle
    {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (P : Fin r → ℤ×ℤ) (Q : Fin s → ℤ×ℤ) (R : Fin t → ℤ×ℤ)
    (hzero : (∑ i,P i)+(∑ j,Q j)+(∑ k,R k)=0)
    (hcap : (r:ℤ)*s*t ≤ davenport_det (∑ i,P i) (∑ j,Q j)) :
    ∃ i j k, (r:ℤ)+s+t ≤ davenport_det (P i) (Q j)+davenport_det (Q j) (R k)+
      davenport_det (R k) (P i) := by
  classical
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  haveI : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  haveI : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  by_contra! h
  let L : ℤ := (r:ℤ)+s+t
  have e : (∑ _i : Fin r,∑ _j : Fin s,∑ _k : Fin t, L) = L*((r:ℤ)*s*t) := by simp [nsmul_eq_mul] <;> ring
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin r))
    (fun i _ => Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin s))
      (fun j _ => Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin t)) (fun k _ => h i j k)))
  rw [planar_three_block_signed_area_identity P Q R hzero] at hh
  change L*_ < ∑ _i : Fin r,∑ _j : Fin s,∑ _k : Fin t, L at hh
  rw [e] at hh
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hcap (by dsimp [L]; positivity))) hh
