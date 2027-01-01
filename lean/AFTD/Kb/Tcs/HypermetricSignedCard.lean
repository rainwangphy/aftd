import AFTD.Prelude

/-!
# hypermetric_signed_card

Topic: combinatorics   Node: 0b1353708d5e

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For every natural s the upper half of Fin (2s), starting at s, and its complement both have cardinality s.
-/

theorem hypermetric_signed_card (s : ℕ) :
    let N : Finset (Fin (2*s)) := Finset.univ.filter fun i => s ≤ i.val
    N.card = s ∧ Nᶜ.card = s := by
  intro N
  have cnt : N.card = s := by
    calc
      _ = (Finset.univ : Finset (Fin s)).card := by
        symm
        refine Finset.card_bij (fun i _ => (⟨s + i.val, by omega⟩ : Fin (2*s))) ?_ ?_ ?_
        · intro i _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro a _ b _ e
          exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
        · intro i hi
          have := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.val-s,by omega⟩,Finset.mem_univ _,?_⟩
          ext
          dsimp
          omega
      _ = _ := by simp
  have h := Finset.card_compl_add_card N
  rw [Fintype.card_fin] at h
  exact ⟨cnt,by omega⟩
