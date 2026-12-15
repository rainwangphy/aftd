import AFTD.Prelude
import AFTD.Kb.Tcs.LuCubicChoiceConflict

/-!
# lu_two_slot_residue_bound

Topic: graphs   Node: a95e53e21fe3

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. A coefficient model for two consecutive paired tests, varying the linear cofactor. Effective with many split places. The counting bound is trivial over the smallest fields.

Over q elements index nonzero places b by a finite set I. Give each place two distinct local values z,u. Outside at most q³ times 12^|I| residue vectors V, if all entries of V are nonzero, any choice of field elements p,r,L and a vector R admits some place and a local value a from z,u for which t=(a−R)/V avoids 0 and b−p, and L+bt avoids 0 and p²−r−bp+b². In the odd prefix application V consists of evaluations of a monic prime whose next two coefficients are p,r, and R consists of evaluations of the local root whose leading slot is L.
-/

namespace LUTwin
open Finset Classical
noncomputable section
variable {F : Type} [Field F]

def forbidden (b p r L : F) : Finset F :=
  {0,b-p,-L/b,(p^2-r-b*p+b^2-L)/b}

def bad (b p r L w : F) : Finset F :=
  ((forbidden b p r L).offDiag).image fun t => w/(t.1-t.2)

lemma size (b p r L w : F) : (bad b p r L w).card ≤ 12 := by
  apply card_image_le.trans
  have a : (forbidden b p r L).card ≤ 4 := by
    unfold forbidden
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
  rw [offDiag_card]
  generalize (forbidden b p r L).card = n at a ⊢
  interval_cases n <;> decide

lemma avoids {b p r L t : F} (hb : b≠0) (h : t∉forbidden b p r L) :
    t≠0 ∧ t≠b-p ∧ L+b*t≠0 ∧ L+b*t≠p^2-r-b*p+b^2 := by
  simp only [forbidden,mem_insert,mem_singleton,not_or] at h
  refine ⟨h.1,h.2.1,fun z => h.2.2.1 ((eq_div_iff hb).mpr ?_),
    fun z => h.2.2.2 ((eq_div_iff hb).mpr ?_)⟩ <;> linear_combination z

lemma local_choice {b z u v : F} (hb : b≠0) (hz : z≠u) (hv : v≠0) (p r L R : F)
    (h : v ∉ bad b p r L (z-u)) :
    ∃ a : F, (a=z ∨ a=u) ∧ (a-R)/v ∉ forbidden b p r L := by
  by_cases l : (z-R)/v ∈ forbidden b p r L
  · refine ⟨u,.inr rfl,fun k => h ?_⟩
    have d : (z-R)/v-(u-R)/v=(z-u)/v := by rw [←sub_div,sub_sub_sub_cancel_right]
    have e := d.trans_ne (div_ne_zero (sub_ne_zero.mpr hz) hv)
    exact mem_image.mpr ⟨(_, _),mem_offDiag.mpr ⟨l,k,sub_ne_zero.mp e⟩,by
      dsimp only
      rw [d,div_div_eq_mul_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]⟩
  exact ⟨z,.inl rfl,l⟩

end
end LUTwin

open Finset Classical LUTwin in
theorem lu_two_slot_residue_bound {F I : Type} [Field F] [Fintype F] [Fintype I]
    (b z u : I → F) (hb : ∀ i, b i≠0) (hz : ∀ i, z i≠u i) :
    ∃ S : Finset (I → F), S.card ≤ Fintype.card F^3 * 12^Fintype.card I ∧
      ∀ V : I → F, (∀ i, V i≠0) → V ∉ S → ∀ (p r L : F) (R : I → F),
        ∃ (i : I) (a : F), (a=z i ∨ a=u i) ∧
          let t := (a-R i)/V i
          t≠0 ∧ t≠b i-p ∧ L+b i*t≠0 ∧ L+b i*t≠p^2-r-b i*p+(b i)^2 := by
  let U (v : F × F × F) := Fintype.piFinset fun i : I => bad (b i) v.1 v.2.1 v.2.2 (z i-u i)
  have c (v : F × F × F) : (U v).card ≤ 12^Fintype.card I := by
    unfold U
    rw [Fintype.card_piFinset]
    refine (prod_le_prod' (g:=fun _ : I => (12:ℕ)) (fun _ _ => size ..)).trans ?_
    simp
  refine ⟨univ.biUnion U,?_,?_⟩
  · refine (card_biUnion_le ..).trans ((sum_le_sum (fun v _ => c v)).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_prod,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro V hV h p r L R
    have hn : V ∉ U (p,r,L) := fun k => h (mem_biUnion.mpr ⟨_,mem_univ _,k⟩)
    unfold U at hn
    rw [Fintype.mem_piFinset] at hn
    obtain ⟨i,k⟩ := not_forall.mp hn
    obtain ⟨a,ha,j⟩ := local_choice (hb i) (hz i) (hV i) p r L (R i) k
    exact ⟨i,a,ha,avoids (hb i) j⟩
