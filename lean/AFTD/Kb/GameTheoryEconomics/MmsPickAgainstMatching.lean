import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_pick_against_matching

Topic: fair_division   Node: 34bf148dc7e1

Provenance: helper lemma. OP-4106, IN-2833. Pairing argument for the alternating game of mms_single_deletion_orientation, following the game model of arXiv:2506.21493.

For a monotone winning predicate on a finite board, any second-player win yields a winning subset avoiding a specified point and containing no two distinct partners in a specified matching on the remaining board. The point may be outside the board.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 3200

theorem mms_pick_against_matching {α : Type} [DecidableEq α] (U : Finset α)
    (W : Finset α → Prop) (m : Monotone W) (e : α)
    (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (matchR : ∀ x ∈ U.erase e, ∀ y ∈ U.erase e, ∀ z ∈ U.erase e,
      x ≠ y → x ≠ z → R x y → R x z → y = z)
    (win : MmsPicking.play U W false) :
    ∃ S ⊆ U.erase e, W S ∧ ∀ x ∈ S, ∀ y ∈ S, R x y → x = y := by
  have aux (V : Finset α) (F : Finset α → Prop) (sub : V ⊆ U.erase e)
      (h : MmsPicking.play V F true) :
      ∃ S ⊆ V, F S ∧ ∀ x ∈ S, ∀ y ∈ S, R x y → x = y := by
    induction V using Finset.strongInductionOn generalizing F with
    | _ V ih =>
      by_cases ne : V.Nonempty
      · obtain ⟨x,hx,t⟩ := (MmsPicking.first ne).mp h
        let G := fun S => F (insert x S)
        have rest : ∃ T ⊆ V.erase x, MmsPicking.play T G true ∧ ∀ y ∈ T, ¬ R x y := by
          by_cases a : (V.erase x).Nonempty
          · have choose : ∃ z ∈ V.erase x, ∀ y ∈ V.erase x, R x y → y = z := by
              by_cases k : ∃ y ∈ V.erase x, R x y
              · obtain ⟨z,hz,kz⟩ := k
                refine ⟨z,hz,fun y hy ry => matchR x (sub hx) y
                  (sub (Finset.mem_erase.mp hy).2) z (sub (Finset.mem_erase.mp hz).2)
                  (Finset.mem_erase.mp hy).1.symm (Finset.mem_erase.mp hz).1.symm ry kz⟩
              obtain ⟨z,hz⟩ := a
              exact ⟨z,hz,fun y hy ry => (k ⟨y,hy,ry⟩).elim⟩
            obtain ⟨z,hz,f⟩ := choose
            exact ⟨_, Finset.erase_subset z _, (MmsPicking.second a).mp t z hz,
              fun y hy ry => (Finset.mem_erase.mp hy).1 (f y (Finset.mem_erase.mp hy).2 ry)⟩
          refine ⟨_,Finset.Subset.refl _,(MmsPicking.finish a true).mpr
            ((MmsPicking.finish a false).mp t),fun y hy => ?_⟩
          exact (a ⟨y,hy⟩).elim
        obtain ⟨T,subT,wT,avoid⟩ := rest
        have sm := Finset.ssubset_of_subset_of_ssubset subT (Finset.erase_ssubset hx)
        obtain ⟨S,ss,ws,indS⟩ := ih T sm G (sm.1.trans sub) wT
        refine ⟨insert x S,Finset.insert_subset hx (ss.trans sm.1),ws,?_⟩
        intro y hy z hz r
        rcases Finset.mem_insert.mp hy with rfl|a <;> rcases Finset.mem_insert.mp hz with rfl|b
        · rfl
        · exact (avoid _ (ss b) r).elim
        · exact (avoid _ (ss a) (sym _ _ r)).elim
        · exact indS _ a _ b r
      exact ⟨∅,Finset.empty_subset _,(MmsPicking.finish ne true).mp h,by simp⟩
  apply aux (U.erase e) W (Finset.Subset.refl _)
  by_cases he : e ∈ U
  · exact (MmsPicking.second ⟨e,he⟩).mp win e he
  rw [Finset.erase_eq_of_notMem he]
  exact (MmsPicking.tempo _ _ m win).1
