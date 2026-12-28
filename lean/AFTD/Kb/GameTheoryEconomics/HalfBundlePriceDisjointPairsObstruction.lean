import AFTD.Prelude

/-!
# half_bundle_price_disjoint_pairs_obstruction

Topic: fair_division   Node: 9058c7aac48e

Provenance: helper lemma. OP-4146, lower-forest.md section 4. Obstruction to using just disjoint pairs to pay column prices in the route to half_bundle_price_quarters. Specialize to c=1/4 and multiply by 24.

There is a nonnegative integer matrix on ten rows indexed by Option (Fin 3 × Option (Fin 2)) and fifteen columns indexed by Fin 3 × Option (Fin 2 × Bool), of row sums 24, column sums at most 18 and acyclic support, with three marked columns H of sum 18 each. Acyclic means that every nonempty set of positive positions has a position unique in its row or its column within the set. For each i in Option (Fin 3), give the row obtained by mapping b to (b,none) two supported columns P(i), with distinct rows given disjoint pairs. Such a choice exists. For every such choice, award a row 28 if both its columns are marked and otherwise 22 per marked column. The combined award is strictly less than the sum of the matrix entries on the marked columns.
-/

open Finset

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

theorem half_bundle_price_disjoint_pairs_obstruction :
    ∃ (x : Option (Fin 3 × Option (Fin 2)) → Fin 3 × Option (Fin 2 × Bool) → ℕ)
      (H : Finset (Fin 3 × Option (Fin 2 × Bool))),
      H.card = 3 ∧
      (∀ i, ∑ j, x i j = 24) ∧
      (∀ j, ∑ i, x i j ≤ 18) ∧
      (∀ j ∈ H, ∑ i, x i j = 18) ∧
      (∀ E : Finset (Option (Fin 3 × Option (Fin 2)) × (Fin 3 × Option (Fin 2 × Bool))),
        E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) ∧
      let fits := fun P : Option (Fin 3) → Finset (Fin 3 × Option (Fin 2 × Bool)) =>
        (∀ i, (P i).card = 2) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ i, ∀ g ∈ P i, 0 < x (i.map fun b => (b,none)) g)
      (∃ P, fits P) ∧ ∀ P, fits P →
        (∑ i, if (P i ∩ H).card = 2 then 28 else 22*(P i ∩ H).card) <
          ∑ j ∈ H, ∑ i, x i j := by
  let x : Option (Fin 3 × Option (Fin 2)) → Fin 3 × Option (Fin 2 × Bool) → ℕ :=
    fun i g => match i with
    | none => if g.2 = none then 8 else 0
    | some (b,none) => if b = g.1 then
        match g.2 with
        | none => 10
        | some (_,false) => 7
        | some (_,true) => 0
      else 0
    | some (b,some t) => if g = (b,some (t,true)) then 18
        else if g = (b,some (t,false)) then 6 else 0
  let H : Finset (Fin 3 × Option (Fin 2 × Bool)) := {(0,none),(1,none),(2,none)}
  have hH : H.card = 3 := by unfold H; decide
  have price : (∑ j ∈ H, ∑ i, x i j) = 54 := by unfold H x; decide
  have center : ∀ g, 0 < x none g → g ∈ H := by unfold H x; decide
  refine ⟨x, H, hH, ?_, ?_, ?_, ?_, ?_⟩
  · unfold x
    decide
  · unfold x
    decide
  · unfold H x
    decide
  · let depth (k : ℕ) := if k = 18 then 4 else if k = 6 then 3 else
        if k = 7 then 2 else if k = 10 then 1 else 0
    have priority : ∀ i j, 0 < x i j →
        (∀ g, 0 < x i g → depth (x i g) ≤ depth (x i j) → g = j) ∨
        (∀ a, 0 < x a j → depth (x a j) ≤ depth (x i j) → a = i) := by
      unfold depth x
      decide
    intro E hE hp
    obtain ⟨⟨i,j⟩,hij,hmax⟩ := exists_max_image E (fun e => depth (x e.1 e.2)) hE
    refine ⟨(i,j),hij,?_⟩
    rcases priority i j (hp _ hij) with hr|hc
    · left
      rintro ⟨a,g⟩ h he
      change a = i at he
      subst a
      exact Prod.ext rfl (hr g (hp _ h) (hmax _ h))
    right
    rintro ⟨a,g⟩ h he
    change g = j at he
    subst g
    exact Prod.ext (hc a (hp _ h) (hmax _ h)) rfl
  dsimp only
  constructor
  · refine ⟨fun i => match i with
      | none => {(0,none),(1,none)}
      | some b => {(b,some (0,false)), (b,some (1,false))}, ?_⟩
    unfold x
    decide
  intro P hP
  have h0 : (P none ∩ H).card = 2 := by
    rw [inter_eq_left.mpr (show P none ⊆ H from fun g hg =>
      center g (hP.2.2 none g hg))]
    exact hP.1 none
  have count : (∑ i, (P i ∩ H).card) ≤ 3 := by
    rw [← card_biUnion (s := univ) (t := fun i => P i ∩ H)
      (fun i _ j _ h => (hP.2.1 i j h).mono inter_subset_left inter_subset_left)]
    exact (card_le_card (show (univ.biUnion fun i => P i ∩ H) ⊆ H by
      intro j hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      exact (mem_inter.mp hi).2)).trans hH.le
  have pay (i : Option (Fin 3)) :
      (if (P i ∩ H).card = 2 then 28 else 22*(P i ∩ H).card) +
      (if i = none then 16 else 0) ≤ 22*(P i ∩ H).card := by
    by_cases he : i = none
    · subst i
      norm_num [h0]
    rw [if_neg he]
    split <;> omega
  have result := sum_le_sum (s:=univ) (fun i _ => pay i)
  rw [sum_add_distrib, ← mul_sum] at result
  have centerGain : (∑ i : Option (Fin 3), if i = none then 16 else 0 : ℕ) = 16 := by decide
  rw [price]
  omega
