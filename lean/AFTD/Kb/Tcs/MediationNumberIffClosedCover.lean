import AFTD.Prelude
import AFTD.Kb.Tcs.MediationNumber
import AFTD.Kb.Tcs.MediationNumberAttained
import AFTD.Kb.Tcs.DigraphIsLoopless
import AFTD.Kb.Tcs.DigraphIsMediated
import AFTD.Kb.Tcs.DigraphMaxInDegree
import AFTD.Kb.Tcs.DigraphInDegree

/-!
# mediation_number_iff_closed_cover

Topic: combinatorics   Node: a0c997737018

Provenance: helper lemma. For OP-4050, extending the deletion argument in Section 4 of arXiv:2612.28217.

The mediation number of n is at most k precisely when there are n blocks indexed by the n points, each containing its index and of size at most k+1, and every pair of points lies in a common block.
-/

open Finset in
theorem mediation_number_iff_closed_cover (n k : ℕ) :
    mediation_number n ≤ k ↔
    ∃ B : Fin n → Finset (Fin n), (∀ w, w ∈ B w) ∧
      (∀ w, (B w).card ≤ k+1) ∧ ∀ x y, ∃ w, x ∈ B w ∧ y ∈ B w := by
  classical
  constructor
  · intro h
    obtain ⟨D,hl,hm,he⟩ := mediation_number_attained n
    let B (w : Fin n) := insert w (univ.filter fun x => D.Adj x w)
    have mem (w x : Fin n) : x ∈ B w ↔ x=w ∨ D.Adj x w := by simp [B]
    refine ⟨B,fun w => (mem w w).mpr (.inl rfl),?_,?_⟩
    · intro w
      have d : digraph_in_degree D w ≤ k := by
        apply le_trans _ (he.le.trans h)
        exact le_sup (f:=fun v => digraph_in_degree D v) (mem_univ w)
      exact (card_insert_le _ _).trans (Nat.add_le_add_right d 1)
    · intro x y
      simp only [mem]
      by_cases eq : x=y
      · exact ⟨y,.inl eq,.inl rfl⟩
      rcases hm x y eq with h | h | ⟨w,a,b⟩
      · exact ⟨y,.inr h,.inl rfl⟩
      · exact ⟨x,.inl rfl,.inr h⟩
      · exact ⟨w,.inr a,.inr b⟩
  · rintro ⟨B,center,size,cov⟩
    let D : Digraph (Fin n) := ⟨fun x w => x ≠ w ∧ x ∈ B w⟩
    have hl : digraph_is_loopless D := fun w h => h.1 rfl
    have hm : digraph_is_mediated D := by
      intro x y ne
      obtain ⟨w,hx,hy⟩ := cov x y
      by_cases ex : x = w
      · subst w; exact .inr (.inl ⟨ne.symm,hy⟩)
      by_cases ey : y = w
      · subst w; exact .inl ⟨ne,hx⟩
      exact .inr (.inr ⟨w,⟨ex,hx⟩,ey,hy⟩)
    letI : DecidableRel D.Adj := fun _ _ => Classical.propDecidable _
    have hD : digraph_max_in_degree D ≤ k := by
      apply Finset.sup_le
      intro w _
      unfold digraph_in_degree
      refine le_trans (card_le_card (t:=(B w).erase w) ?_) ?_
      · intro x hx
        exact mem_erase.mpr (mem_filter.mp hx).2
      rw [card_erase_of_mem (center w)]
      have := size w
      omega
    exact le_trans (Nat.sInf_le (s:={l | ∃ E : Digraph (Fin n), digraph_is_loopless E ∧
      digraph_is_mediated E ∧ digraph_max_in_degree E = l}) ⟨D,hl,hm,rfl⟩) hD
