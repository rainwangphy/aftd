import AFTD.Prelude
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap

/-!
# positive_cost_quotient_subatom

Topic: elementary_number_theory   Node: 36f1a8945b6a

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

From a zero-sum quotient multiset of positive additive cost, extract a submultiset whose image is a minimal zero-sum and whose cost retains any lower bound valid for all positive-cost zero sums.
-/

set_option maxHeartbeats 1200000

open Multiset

theorem positive_cost_quotient_subatom {α G : Type*} [AddCommGroup G] (O : Multiset α)
    (phase : α → G) (cost : α → ℤ) (T : ℤ)
    (zero : (O.map phase).sum=0) (pos : 0 < (O.map cost).sum)
    (gap : ∀ U ≤ O,(U.map phase).sum=0 → 0 < (U.map cost).sum → T ≤ (U.map cost).sum) :
    ∃ U ≤ O, (U.map phase).sum=0 ∧ T ≤ (U.map cost).sum ∧
      ∀ V < U.map phase,V.sum=0 → V=0 := by
  classical
  let S := O.powerset.toFinset.filter (fun U => (U.map phase).sum=0 ∧ 0 < (U.map cost).sum)
  have mem (U) : U ∈ S ↔ U ≤ O ∧ (U.map phase).sum=0 ∧ 0 < (U.map cost).sum := by
    simp only [S,Finset.mem_filter,mem_toFinset,mem_powerset]
  obtain ⟨U,hm,minimal⟩ := S.exists_min_image Multiset.card ⟨O,(mem O).mpr ⟨le_rfl,zero,pos⟩⟩
  obtain ⟨uo,uz,cp⟩ := (mem U).mp hm
  refine ⟨U,uo,uz,gap U uo uz cp,?_⟩
  intro V lt z
  by_contra nonempty
  obtain ⟨W,wu,e⟩ := submultiset_lifts_through_map phase U V lt.le
  have wn : W ≠ 0 := by intro eq;rw [eq,map_zero] at e;exact nonempty e.symm
  have wz : (W.map phase).sum=0 := e ▸ z
  obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp wu
  have remain : R < U := eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) wn.symm)
  have rz : (R.map phase).sum=0 := by simpa only [eq,map_add,sum_add,wz,zero_add] using uz
  by_cases wp : 0 < (W.map cost).sum
  · have wm := minimal W ((mem W).mpr ⟨wu.trans uo,wz,wp⟩)
    have wc := card_lt_card lt
    rw [← e,card_map,card_map] at wc
    omega
  · have rp : 0 < (R.map cost).sum := by rw [eq,map_add,sum_add] at cp;omega
    exact (card_lt_card remain).not_ge (minimal R ((mem R).mpr ⟨remain.le.trans uo,rz,rp⟩))
