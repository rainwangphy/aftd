import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_unpad

Topic: fair_division   Node: 3a26c0b03fc5

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Refine by the rank of the score paired with a fixed index.

A solution for all injective common scores and all binary rows on m+28 items suffices for arbitrary common scores and all binary rows on m items.
-/

namespace EfUnpad
open Finset EfBridge
variable {m : ℕ}

/-- Refine a finite ranking by an enumeration, then count the strictly lower keys. -/
lemma refine_values {α : Type} [Fintype α] (v : α → ℝ) :
    ∃ w : α → ℝ, Function.Injective w ∧ ∀ X Y, w X ≤ w Y → v X ≤ v Y := by
  classical
  let e := Fintype.equivFin α
  let key (X : α) : ℝ ×ₗ Fin (Fintype.card α) := toLex (v X,e X)
  let below (X : α) := univ.filter (fun Y => key Y < key X)
  let w (X : α) : ℝ := (below X).card
  have inc (X Y : α) (lt : key X < key Y) : w X < w Y := by
    have sub : below X ⊆ below Y := fun Z h =>
      mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp h).2 lt⟩
    have mem : X ∈ below Y := mem_filter.mpr ⟨mem_univ _,lt⟩
    have ne : X ∉ below X := fun h => (lt_irrefl _) (mem_filter.mp h).2
    exact Nat.cast_lt.mpr (card_lt_card ⟨sub,fun back => ne (back mem)⟩)
  have reflect (X Y : α) (le : w X ≤ w Y) : key X ≤ key Y :=
    le_of_not_gt (fun lt => (inc Y X lt).not_ge le)
  refine ⟨w,?_,fun X Y le => Prod.Lex.monotone_fst (key X) (key Y) (reflect X Y le)⟩
  intro X Y eq
  have ke := le_antisymm (reflect X Y eq.le) (reflect Y X eq.ge)
  exact e.injective (congrArg (fun z : ℝ ×ₗ Fin (Fintype.card α) => (ofLex z).2) ke)

def realPart (X : Bag (m+28)) : Bag m :=
  univ.filter (fun x => Fin.castAdd 28 x ∈ X)

lemma real_mem (X : Bag (m+28)) (x : Fin m) :
    x ∈ realPart X ↔ Fin.castAdd 28 x ∈ X := by simp [realPart]

lemma real_bag (a : Fin (m+28) → Slot) (i : Slot) :
    realPart (bag a i) = bag (fun x : Fin m => a (Fin.castAdd 28 x)) i := by
  ext x
  simp [real_mem,bag]

lemma real_erase (X : Bag (m+28)) (x : Fin m) :
    realPart (X.erase (Fin.castAdd 28 x)) = (realPart X).erase x := by
  ext y
  simp [real_mem,Fin.castAdd_inj]

lemma dummy_erase (X : Bag (m+28)) (g : Fin (m+28))
    (hg : ¬ ∃ x : Fin m, Fin.castAdd 28 x = g) :
    realPart (X.erase g) = realPart X := by
  ext y
  have ne : Fin.castAdd 28 y ≠ g := fun h => hg ⟨y,h⟩
  simp [real_mem,ne]

lemma project (u : Bag m → ℝ) (w : Bag (m+28) → ℝ)
    (weak : ∀ X Y, w X ≤ w Y → u (realPart X) ≤ u (realPart Y))
    (X Y : Bag (m+28)) (ok : winner w X Y) :
    winner u (realPart X) (realPart Y) := by
  rcases ok with le|⟨g,hg,le⟩
  · exact Or.inl (weak _ _ le)
  have h := weak _ _ le
  by_cases eg : ∃ x : Fin m, Fin.castAdd 28 x = g
  · obtain ⟨x,rfl⟩ := eg
    rw [real_erase,real_erase] at h
    exact Or.inr ⟨x,by simpa only [mem_union,real_mem] using hg,h⟩
  rw [dummy_erase _ _ eg,dummy_erase _ _ eg] at h
  exact Or.inl h

end EfUnpad

open EfBridge EfUnpad

theorem ef1_four_unpad (m : ℕ)
    (H : ∀ (v : Bag (m+28) → ℝ) (h : Bag (m+28) → Prop),
      Function.Injective v → solution v h)
    (v : Bag m → ℝ) (h : Bag m → Prop) : solution v h := by
  classical
  obtain ⟨w,inj,weak⟩ := refine_values (fun X : Bag (m+28) => v (realPart X))
  let high := fun X : Bag (m+28) => h (realPart X)
  obtain ⟨a,ha⟩ := H w high inj
  refine ⟨fun x => a (Fin.castAdd 28 x),?_⟩
  intro i j
  rw [← real_bag a i,← real_bag a j]
  refine project _ _ ?_ _ _ (ha i j)
  intro X Y le
  by_cases e : i = 3
  · simpa only [if_pos e,binary,high] using le
  rw [if_neg e] at le ⊢
  exact weak X Y le
