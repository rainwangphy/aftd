import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve

/-!
# balanced_grid_cut_obstruction

Topic: fair_division   Node: b2d51bb9f26a

Provenance: helper lemma. OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the restriction to transversals of item groups as a way to omit some value levels. See experiment 86917. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

On items indexed by two coordinates each ranging over three blocks of sixteen labels, there are six natural number scores such that for any two-coloring with at least 768 items of each color some score has at least 1536 zeros and needs at least eight cut values at most sixteen to separate the levels occurring in both colors. Separation means that for any such two levels x below y, some cut is strictly above x and at most y.
-/

open Finset
set_option maxHeartbeats 1200000

namespace GridLimit
abbrev Row := Fin 16
abbrev Axis := Fin 3 × Row
abbrev Item := Axis × Axis
def level (a : Row) := a.val + 1

def mixed (v : Item → ℕ) (c : Item → Bool) (t : ℕ) :=
  ∀ b : Bool, ∃ x, v x = t ∧ c x = b

def atCell (z : Bool) (x y : Axis) : Item := if z then (x,y) else (y,x)
def score (z : Bool) (i : Fin 3) (x : Item) : ℕ :=
  let a := if z then x.1 else x.2
  if a.1 = i then level a.2 else 0

noncomputable def exposed (c : Item → Bool) (z : Bool) (i : Fin 3) : Finset Row := by
  classical
  exact univ.filter fun r => mixed (score z i) c (level r)
noncomputable def badLines (c : Item → Bool) (z : Bool) : Finset Axis :=
  univ.biUnion fun i => ({i} : Finset (Fin 3)) ×ˢ exposed c z i

lemma bound (z : Bool) (c : Item → Bool)
    (sm : ∀ i, (exposed c z i).card ≤ 8) : (badLines c z).card ≤ 24 := by
  unfold badLines
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _i : Fin 3, (8 : ℕ))
  · apply sum_le_sum
    intro i hi
    simpa using sm i
  simp

lemma constant_line (z : Bool) (c : Item → Bool) (u : Axis) (ok : u ∉ badLines c z)
    (v w : Axis) : c (atCell z u v) = c (atCell z u w) := by
  classical
  obtain ⟨i,r⟩ := u
  by_contra ne
  apply ok
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
  unfold exposed
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun b => ?_⟩
  have yes (a) : score z i (atCell z (i,r) a) = level r := by
    cases z <;> simp [score,atCell]
  by_cases h : c (atCell z (i,r) v) = b
  · exact ⟨_,yes v,h⟩
  refine ⟨_,yes w,?_⟩
  revert ne h
  generalize c (atCell z (i,r) v) = s
  generalize c (atCell z (i,r) w) = t
  cases b <;> cases s <;> cases t <;> decide

lemma rich (c : Item → Bool) (eq : ∀ b, 768 ≤ (univ.filter fun x => c x = b).card) :
    ∃ z i, 8 < (exposed c z i).card := by
  by_contra! fail
  have sz (z) := bound z c (fail z)
  have ex (z) : ∃ u, u ∉ badLines c z := by
    by_contra! no
    have le := card_le_card (show univ ⊆ badLines c z from fun i _ => no i)
    have e : (univ : Finset Axis).card = 48 := by simp [Axis,Row]
    have := sz z
    omega
  obtain ⟨a,ha⟩ := ex true
  obtain ⟨b,hb⟩ := ex false
  let d := c (a,b)
  let W := univ.filter fun x => c x = !d
  have sub : W ⊆ badLines c true ×ˢ badLines c false := by
    rintro ⟨x,y⟩ hx
    have no : c (x,y) ≠ d := by
      have e := (mem_filter.mp hx).2
      rw [e]
      cases d <;> decide
    apply mem_product.mpr
    constructor
    · by_contra nx
      exact no ((constant_line true c x nx y b).trans (constant_line false c b hb x a))
    by_contra ny
    exact no ((constant_line false c y ny x a).trans (constant_line true c a ha y b))
  have lo : 768 ≤ W.card := eq _
  have hi := card_le_card sub
  rw [card_product] at hi
  exact (by decide : ¬ (768 : ℕ) ≤ 24 * 24) (lo.trans (hi.trans (Nat.mul_le_mul (sz _) (sz _))))

lemma zeros (z : Bool) (i : Fin 3) :
    1536 ≤ (univ.filter fun x => score z i x = 0).card := by
  let F := ((univ.erase i) ×ˢ (univ : Finset Row))
  have sz : (F ×ˢ (univ : Finset Axis)).card = 1536 := by simp [F,Axis,Row]
  have sz' : ((univ : Finset Axis) ×ˢ F).card = 1536 := by simp [F,Axis,Row]
  cases z
  · rw [← sz']
    apply card_le_card
    rintro ⟨⟨a,b⟩,⟨j,r⟩⟩ hx
    simp [score,show j ≠ i by simpa [F] using hx]
  rw [← sz]
  apply card_le_card
  rintro ⟨⟨j,r⟩,⟨a,b⟩⟩ hx
  simp [score,show j ≠ i by simpa [F] using hx]
lemma cuts (z : Bool) (i : Fin 3) (c : Item → Bool) (small : 8 < (exposed c z i).card)
    (T : Finset ℕ)
    (cover : ∀ x y : ℕ, mixed (score z i) c x → mixed (score z i) c y → x < y →
      ∃ t ∈ T, x < t ∧ t ≤ y) : 8 ≤ (T.filter (· ≤ 16)).card := by
  classical
  let F := exposed c z i
  let U := insert 0 (T.filter (· ≤ 16))
  have below (r : Row) : ∃ t ∈ U, t ≤ level r ∧ ∀ a ∈ U, a ≤ level r → a ≤ t := by
    let W := U.filter (· ≤ level r)
    have non : W.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,Nat.zero_le _⟩⟩
    obtain ⟨t,ht,mx⟩ := exists_max_image W id non
    exact ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2,fun a ha e => mx _ (mem_filter.mpr ⟨ha,e⟩)⟩
  choose k hk le mx using below
  have lt (x y : Row) (hx : x ∈ F) (hy : y ∈ F) (l : level x < level y) : k x < k y := by
    obtain ⟨t,ht,lx,ly⟩ := cover _ _ ((mem_filter.mp hx).2) ((mem_filter.mp hy).2) l
    have tu : t ∈ U := mem_insert_of_mem (mem_filter.mpr ⟨ht,ly.trans y.isLt⟩)
    exact lt_of_lt_of_le (lt_of_le_of_lt (le x) lx) (mx y t tu ly)
  have inj : Set.InjOn k F := by
    intro x hx y hy eq
    apply Fin.ext
    have e := le_antisymm (le_of_not_gt fun h => (lt y x hy hx h).ne eq.symm)
      (le_of_not_gt fun h => (lt x y hx hy h).ne eq)
    unfold level at e
    omega
  have bound := card_le_card (show F.image k ⊆ U by
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact hk x)
  rw [card_image_iff.mpr inj] at bound
  change 8 < F.card at small
  have sz : U.card ≤ (T.filter (· ≤ 16)).card + 1 := card_insert_le _ _
  omega

end GridLimit
open GridLimit

theorem balanced_grid_cut_obstruction :
    ∃ v : Bool → Fin 3 → Item → ℕ, ∀ c : Item → Bool,
    (∀ b, 768 ≤ (univ.filter fun x => c x = b).card) →
    ∃ z i, 1536 ≤ (univ.filter fun x => v z i x = 0).card ∧
      ∀ T : Finset ℕ, (∀ x y, mixed (v z i) c x → mixed (v z i) c y → x < y →
        ∃ t ∈ T, x < t ∧ t ≤ y) → 8 ≤ (T.filter (· ≤ 16)).card := by
  refine ⟨score,fun c eq => ?_⟩
  obtain ⟨z,i,sm⟩ := rich c eq
  exact ⟨z,i,zeros z i,cuts z i c sm⟩
