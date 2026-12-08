import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# six_point_square_atom_can_require_all_but_one_coordinate_interval

Topic: elementary_number_theory   Node: 5cab001c8b1f

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

There exists a six-point atom in the radius-two square for which releasing any two multiplicity intervals permits an integral relation of strictly intermediate signed length.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

theorem six_point_square_atom_can_require_all_but_one_coordinate_interval :
    ∃ (P : Fin 6 → ℤ×ℤ) (x : Fin 6 → ℕ),
      Function.Injective P ∧ (∀ i,P i ∈ int_box_two 2 ∧ 0 < x i) ∧
      multiset_is_minimal_zero_sum (∑ i,Multiset.replicate (x i) (P i)) ∧
      ∀ a b : Fin 6,a ≠ b → ∃ y : Fin 6 → ℤ,
        (∑ i,y i*(P i).1)=0 ∧ (∑ i,y i*(P i).2)=0 ∧
        (∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ x i) ∧ 0 < ∑ i,y i ∧ (∑ i,y i) < (∑ i,(x i:ℤ)) := by
  let P : Fin 6 → ℤ×ℤ := ![(-2, -2),(-2, 1),(-1, 2),(2, 0),(1, -1),(1, 1)]
  let x : Fin 6 → ℕ := ![1,1,1,1,2,1]
  let s := ∑ i,Multiset.replicate (x i) (P i)
  let ys : List (Fin 6 → ℤ) := [![0,0,0,-1,1,1],
    ![0,1,-1,0,0,1],
    ![1,-1,1,0,0,1],
    ![1,0,0,0,0,2],
    ![1,0,0,1,-1,1]]
  refine ⟨P,x,?_,?_,?_,?_⟩
  · change ∀ ⦃i j : Fin 6⦄,P i=P j → i=j
    decide +revert
  · decide +revert
  · change multiset_is_minimal_zero_sum s
    have atom : ∀ t ∈ s.powerset,t ≠ 0 → t.sum=0 → t=s := by decide +revert
    exact ⟨by decide +revert,by decide +revert,fun t h => atom t (Multiset.mem_powerset.mpr h)⟩
  · have witness : ∀ a b : Fin 6,a ≠ b → ∃ y ∈ ys,
        (∑ i,y i*(P i).1)=0 ∧ (∑ i,y i*(P i).2)=0 ∧
        (∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ x i) ∧ 0 < ∑ i,y i ∧ (∑ i,y i) < (∑ i,(x i:ℤ)) := by decide +revert
    intro a b ab
    obtain ⟨y,_,good⟩ := witness a b ab
    exact ⟨y,good⟩
