import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efc_pair_token_trap

Topic: fair_division   Node: 24276f8b7de6

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Experiments 94107 and 94112. A two-step obstruction to local reassignment of outstanding claims.

There exist three monotone natural-valued functions on sets of seven goods, zero on the empty set. Put E={0,1}, F={2,3}, T={4,5,6} and U=E union T. For every omission of a row the maximum score assigning E and F to the other two is 4. The maximum of the six scores assigning E,F,E is 5 and assigning E,F,F it is 7. Assigning E,F,T to rows 1,2,0 gives 34 and the other five scores are at most 33. For every deletion of at most two goods from T, giving T to 0, F to 1 and the remainder of the copy of T to 2 yields at least 36. For every pair X in U different from E put Y=U minus X. Assigning X,F,Y to rows 2,0,1 gives 110 and the other five scores are at most 104. Giving Y to 1, X to 2 and a copy of Y after any deletion of at most two goods to 0 gives at least 111.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace PairTrap
open Finset

abbrev Lot := Finset (Fin 7)
abbrev Scores := Fin 3 → ℕ
def E : Lot := {0,1}
def F : Lot := {2,3}
def T : Lot := {4,5,6}
def U : Lot := {0,1,4,5,6}

def value (i : Fin 3) (S : Lot) : ℕ :=
  if i = 0 then
    if T ⊆ S then 30 else if ¬ Disjoint U S then 1 else 0
  else if i = 1 then
    if 3 ≤ (S ∩ U).card ∧ ¬ Disjoint E S then 100 else
    if F ⊆ S then 3 else if E ⊆ S then 1 else 0
  else
    if 2 ≤ (S ∩ U).card ∧ ¬ Disjoint T S then 10 else
    if ¬ Disjoint T S ∨ F ⊆ S then 3 else 0

lemma inc (i : Fin 3) : Monotone (value i) := by
  intro S B h
  have hc : (S ∩ U).card ≤ (B ∩ U).card :=
    card_le_card (inter_subset_inter h Subset.rfl)
  have sub (A : Lot) : A ⊆ S → A ⊆ B := fun hA => hA.trans h
  have hit (A : Lot) : Disjoint A B → Disjoint A S := fun d => d.mono_right h
  by_cases h0 : i = 0
  · simp only [value, if_pos h0]
    split_ifs <;> first | omega | grind
  by_cases h1 : i = 1
  · simp only [value, if_neg h0, if_pos h1]
    split_ifs <;> first | omega | grind
  simp only [value, if_neg h0, if_neg h1]
  split_ifs <;> first | omega | grind

def opt (a b t : Scores) : ℕ :=
  max (max (a 0 + b 1 + t 2) (a 0 + b 2 + t 1))
    (max (max (a 1 + b 0 + t 2) (a 1 + b 2 + t 0))
      (max (a 2 + b 0 + t 1) (a 2 + b 1 + t 0)))

lemma leftOver (i : Fin 3) (S : Lot) (size : S.card = 3) (q : ℕ)
    (single : ∀ g ∈ S, q ≤ value i {g}) (R : Lot) (lim : R.card ≤ 2) :
    q ≤ value i (S \ R) := by
  have miss : ¬ S ⊆ R := fun h => by have := card_le_card h; omega
  obtain ⟨g, hg, ng⟩ := not_subset.mp miss
  exact (single g hg).trans (inc i (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hg, ng⟩)))

def table (X : Lot) : Prop :=
  value 0 X = 1 ∧ value 1 X = 0 ∧ value 2 X = 10 ∧
  value 0 (U \ X) = 1 ∧ value 1 (U \ X) = 100 ∧ value 2 (U \ X) = 10

instance (X : Lot) : Decidable (table X) := by unfold table; infer_instance

lemma scores (X : Lot) (sub : X ⊆ U) (sz : X.card = 2) (ne : X ≠ E) : table X := by
  have pairs : ∀ x y : Fin 7, x < y → ({x,y} : Lot) ⊆ U →
      ({x,y} : Lot) ≠ E → table {x,y} := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp sz
  rcases lt_or_gt_of_ne xy with l|l
  · exact pairs x y l sub ne
  rw [show ({x,y} : Lot) = {y,x} by ext; simp [or_comm]] at sub ne ⊢
  exact pairs y x l sub ne

end PairTrap

open PairTrap Finset

open PairTrap Finset in
/-- There exist three monotone natural-valued functions on sets of seven goods, zero on the empty set. Put E={0,1}, F={2,3}, T={4,5,6} and U=E union T. For every omission of a row the maximum score assigning E and F to the other two is 4. The maximum of the six scores assigning E,F,E is 5 and assigning E,F,F it is 7. Assigning E,F,T to rows 1,2,0 gives 34 and the other five scores are at most 33. For every deletion of at most two goods from T, giving T to 0, F to 1 and the remainder of the copy of T to 2 yields at least 36. For every pair X in U different from E put Y=U minus X. Assigning X,F,Y to rows 2,0,1 gives 110 and the other five scores are at most 104. Giving Y to 1, X to 2 and a copy of Y after any deletion of at most two goods to 0 gives at least 111. -/
theorem efc_pair_token_trap :
    ∃ v : Fin 3 → Finset (Fin 7) → ℕ, (∀ i, v i ∅ = 0 ∧ Monotone (v i)) ∧
      (let a := fun i => v i E
       let b := fun i => v i F
       let t := fun i => v i T
       max (a 1 + b 2) (a 2 + b 1) = 4 ∧
       max (a 0 + b 2) (a 2 + b 0) = 4 ∧
       max (a 0 + b 1) (a 1 + b 0) = 4 ∧
       opt a b a = 5 ∧ opt a b b = 7 ∧
       a 1 + b 2 + t 0 = 34 ∧
       a 0 + b 1 + t 2 ≤ 33 ∧ a 0 + b 2 + t 1 ≤ 33 ∧
       a 1 + b 0 + t 2 ≤ 33 ∧ a 2 + b 0 + t 1 ≤ 33 ∧ a 2 + b 1 + t 0 ≤ 33 ∧
       ∀ R ⊆ T, R.card ≤ 2 → 36 ≤ t 0 + b 1 + v 2 (T \ R)) ∧
      ∀ X ⊆ U, X.card = 2 → X ≠ E →
        let Y := U \ X
        let a := fun i => v i X
        let b := fun i => v i F
        let t := fun i => v i Y
        a 2 + b 0 + t 1 = 110 ∧
        a 0 + b 1 + t 2 ≤ 104 ∧ a 0 + b 2 + t 1 ≤ 104 ∧
        a 1 + b 0 + t 2 ≤ 104 ∧ a 1 + b 2 + t 0 ≤ 104 ∧ a 2 + b 1 + t 0 ≤ 104 ∧
        ∀ R ⊆ Y, R.card ≤ 2 → 111 ≤ t 1 + a 2 + v 0 (Y \ R) := by
  refine ⟨value, fun i => ⟨?_, inc i⟩, ?_, ?_⟩
  · fin_cases i <;> decide
  · dsimp only
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro R _ small
    have h := leftOver 2 T (by decide) 3 (by decide) R small
    rw [show value 0 T = 30 by decide, show value 1 F = 3 by decide]
    omega
  · intro X sub sz ne
    dsimp only
    obtain ⟨x0,x1,x2,y0,y1,y2⟩ := scores X sub sz ne
    have f0 : value 0 F = 0 := by decide
    have f1 : value 1 F = 3 := by decide
    have f2 : value 2 F = 3 := by decide
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro R _ small
    have size : (U \ X).card = 3 := by
      rw [card_sdiff_of_subset sub, sz, show U.card = 5 by decide]
    have pos : ∀ g ∈ U, 1 ≤ value 0 {g} := by decide
    have h := leftOver 0 (U \ X) size 1
      (fun g hg => pos g (mem_sdiff.mp hg).1) R small
    omega
