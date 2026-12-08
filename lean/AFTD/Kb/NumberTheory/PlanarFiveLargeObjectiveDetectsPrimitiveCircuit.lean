import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarRemovablePairDetectsLargePrimitiveCircuit
import AFTD.Kb.NumberTheory.FivePointAtomHasTwoRemovableCoordinateIntervals
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.PlanarCircuitObjective
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# planar_five_large_objective_detects_primitive_circuit

Topic: elementary_number_theory   Node: 7983712a98a1

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

In a positive minimal relation on five distinct planar columns, an integral objective of value L with 4L>3M is attained or exceeded by a primitive signed triangle of the support, if all raw oriented costs are at most M, M≥6, and every parallel pair has a shorter positive signed witness.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

theorem planar_five_large_objective_detects_primitive_circuit
    (P : Fin 5 → ℤ×ℤ) (c : Fin 5 → ℕ) (cp : ∀ i,0 < c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ)))
    (r s : Fin 5) (rank : davenport_det (P r) (P s) ≠ 0)
    (w : Fin 5 → ℤ) (L M : ℤ) (large : 6 ≤ M) (long : 3*M < 4*L)
    (len : ∑ i,(c i:ℤ)*w i = L) (cap : ∀ a b i,planar_circuit_objective P w a b i ≤ M)
    (parallel : ∀ a b : Fin 5,a ≠ b → davenport_det (P a) (P b) = 0 →
      ∃ u v : ℤ, u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧
        0 < u*w a+v*w b ∧ u*w a+v*w b < L) :
    ∃ a b i : Fin 5,0 < davenport_det (P a) (P b) ∧ i ≠ a ∧ i ≠ b ∧
      davenport_triangle_weight (P a) (P b) (P i) = 1 ∧ L ≤ planar_circuit_objective P w a b i := by
  classical
  let gap (a b : Fin 5) := ∀ y : Fin 5 → ℤ,(∑ i,y i*(P i).1) = 0 → (∑ i,y i*(P i).2) = 0 →
    (∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) → 0 < ∑ i,y i*w i → L ≤ ∑ i,y i*w i
  obtain ⟨a,b,ab,sel⟩ := five_point_atom_has_two_removable_coordinate_intervals P r s rank _ (fun i => by exact_mod_cast cp i)
    zero minimal w L (by simpa only [mul_comm] using len) (by omega)
  have rule : gap a b := by
    intro y xx yy bounds pos
    have h := sel y ⟨xx,yy⟩ bounds
    simp only [mul_comm (w _) (y _)] at h
    omega
  have nonzero : davenport_det (P a) (P b) ≠ 0 := by
    intro eq
    obtain ⟨u,v,xx,yy,pos,lt⟩ := parallel a b ab eq
    let y (i : Fin 5) := (if i = a then u else 0)+(if i = b then v else 0)
    have dot (f : Fin 5 → ℤ) : (∑ i,y i*f i) = u*f a+v*f b := by simp [y,add_mul,Finset.sum_add_distrib,ite_mul]
    have hh := rule y ((dot _).trans xx) ((dot _).trans yy) (by intro i ia ib;simp [y,ia,ib]) (by rwa [dot])
    rw [dot] at hh;omega
  have run (a b : Fin 5) (dp : 0 < davenport_det (P a) (P b)) (rg : gap a b) :
      ∃ a b i : Fin 5,0 < davenport_det (P a) (P b) ∧ i ≠ a ∧ i ≠ b ∧
        davenport_triangle_weight (P a) (P b) (P i) = 1 ∧ L ≤ planar_circuit_objective P w a b i := by
    obtain ⟨i,ia,ib,w1,gi⟩ := planar_removable_pair_detects_large_primitive_circuit P w c a b dp L M large long len
      zero.1 zero.2 (cap a b) rg
    exact ⟨a,b,i,dp,ia,ib,w1,gi⟩
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · exact run b a (by dsimp [davenport_det] at neg ⊢;linarith) (fun y xx yy h => rule y xx yy (fun i ia ib => h i ib ia))
  · exact run a b pos rule
