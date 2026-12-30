import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOfPivotBudget
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_fixed_projection

Topic: combinatorics   Node: 39489673dcf4

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Saturated projections along the power route.

A game on U with nonempty edges and no k+2 disjoint wins has a disjoint k-packing completing every loser without a preexisting top in the union if and only if it is the restriction of a saturated game on U with one fresh vertex. The extension preserves all old packing predicates and has as many (k+1)-tops as old tops plus old losers.
-/

namespace Retain.Lock
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)}
  {U X Y W : Finset V} {k : ℕ} {v : V}

/-- A losing mask completes a k-packing without already containing a (k+1)-packing
in the union. Thus making this mask win would introduce a new top. -/
def Fixed (H : Finset (Finset V)) (U : Finset V) (k : ℕ) : Prop :=
  ∀ X ⊆ U, ¬ Pack H X 1 →
    ∃ Y ⊆ U, Disjoint X Y ∧ Pack H Y k ∧ ¬ Pack H (X ∪ Y) (k+1)

def Sat (H : Finset (Finset V)) (W : Finset V) (k : ℕ) : Prop :=
  (∀ a ∈ H, a.Nonempty) ∧ ¬ Pack H W (k+2) ∧
    ∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) (k+1)

noncomputable def loss (H : Finset (Finset V)) (U : Finset V) :=
  cnt U (fun X => ¬ Pack H X 1)

lemma upper (_hv : v ∉ U) (h : Sat H (insert v U) k) : Fixed H U k := by
  intro X hx hx0
  have a := h.2.2 X (hx.trans (subset_insert _ _)) hx0
  obtain ⟨Y,hy,hk,ht,avoid⟩ := Reserve.cut_off (j := k) h.1 v a (by omega)
  rw [Nat.add_sub_cancel_left] at ht
  have d := (subset_sdiff.mp hy).2.symm
  have y : Y ⊆ U := (subset_insert_iff_of_notMem (avoid (by omega))).mp (subset_sdiff.mp hy).1
  refine ⟨Y,y,d,hk,fun b => h.2.1 ?_⟩
  have dis : Disjoint (((insert v U) \ X) \ Y) (X ∪ Y) := by
    simp only [disjoint_left,mem_sdiff,mem_union]
    grind
  exact grow (join_pack (k := k+1) (l := 1) h.1 b ht dis.symm)
    (union_subset ((union_subset hx y).trans (subset_insert _ _)) (sdiff_subset.trans sdiff_subset))

lemma counted (hv : v ∉ U) (h : Sat H (insert v U) k) :
    total H (insert v U) (k+1) = total H U (k+1) + loss H U := by
  have eq : total H (insert v U) (k+1) =
      cnt (insert v U) (fun X => ¬ Pack H X 1) := by
    apply le_antisymm (Budget.count_le h.1 h.2.1)
    rw [Budget.reflected]
    exact cnt_le h.2.2
  have e : cnt U (fun X => ¬ Pack H (insert v X) 1) = total H U (k+1) := by
    rw [Budget.reflected]
    unfold cnt
    refine congrArg Finset.card (filter_congr ?_)
    intro X hx
    have xu := mem_powerset.mp hx
    have ex : insert v U \ insert v X = U \ X := by
      rw [insert_sdiff_insert,sdiff_insert_of_notMem hv]
    constructor
    · intro hw
      rw [← ex]
      exact h.2.2 _ (insert_subset_insert v xu) hw
    · intro t w
      rw [← ex] at t
      exact h.2.1 (grow (join_pack (k := k+1) (l := 1) h.1 t w disjoint_sdiff_self_left)
        (union_subset sdiff_subset (insert_subset_insert v xu)))
  unfold loss
  rw [eq,cnt_insert hv,e,Nat.add_comm]

/-- Keep all old edges and let the fresh point complete each blocker. -/
noncomputable def lift (H : Finset (Finset V)) (U : Finset V) (v : V) (k : ℕ) :=
  (H.filter fun e => e ⊆ U) ∪
    ((U.powerset.filter fun X => ¬ Pack H (U \ X) (k+1)).image fun X => insert v X)

lemma low (hv : v ∉ U) (hx : X ⊆ U) {j : ℕ} :
    Pack (lift H U v k) X j ↔ Pack H X j := by
  constructor
  · intro h
    refine change_edges h ?_
    intro e he ex
    rcases mem_union.mp he with a | a
    · exact (mem_filter.mp a).1
    obtain ⟨Z,_,rfl⟩ := mem_image.mp a
    exact False.elim (hv (hx (ex (mem_insert_self _ _))))
  · intro h
    exact change_edges h fun e he ex =>
      mem_union_left _ (mem_filter.mpr ⟨he,ex.trans hx⟩)

lemma added (h : ¬ Pack H (U \ X) (k+1)) (hx : X ⊆ U) :
    insert v X ∈ lift H U v k :=
  mem_union_right _ (mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_powerset.mpr hx,h⟩,rfl⟩)

lemma lift_sat (hv : v ∉ U) (hne : ∀ a ∈ H, a.Nonempty)
    (hp : ¬ Pack H U (k+2)) (hf : Fixed H U k) :
    Sat (lift H U v k) (insert v U) k := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with t | t
    · exact hne _ (mem_filter.mp t).1
    obtain ⟨X,_,rfl⟩ := mem_image.mp t
    exact insert_nonempty _ _
  · intro h
    have h0 : ¬ Pack (lift H U v k) U (k+2) :=
      fun t => hp ((low hv (Subset.refl _)).mp t)
    obtain ⟨a,ha,va,_,rest⟩ := peel h h0
    rcases mem_union.mp ha with t | t
    · exact hv ((mem_filter.mp t).2 va)
    obtain ⟨X,hx,rfl⟩ := mem_image.mp t
    rw [sdiff_insert_of_notMem hv] at rest
    exact (mem_filter.mp hx).2 ((low hv sdiff_subset).mp rest)
  · intro X hx lose
    by_cases mem : v ∈ X
    · let Y := X.erase v
      have yu : Y ⊆ U := (subset_insert_iff_of_notMem (notMem_erase _ _)).mp
        ((erase_subset v X).trans hx)
      have e : X = insert v Y := (insert_erase mem).symm
      rw [e,insert_sdiff_insert,sdiff_insert_of_notMem hv]
      apply (low hv sdiff_subset).mpr
      by_contra h
      rw [e] at lose
      exact lose (extend (added h yu) (insert_nonempty _ _) (Subset.refl _) pack_zero)
    · have xu := (subset_insert_iff_of_notMem mem).mp hx
      obtain ⟨Y,y,d,t,b⟩ := hf X xu (fun a => lose ((low hv xu).mpr a))
      let Z := U \ (X ∪ Y)
      have q : ¬ Pack H (U \ Z) (k+1) := by
        unfold Z
        rwa [Finset.sdiff_sdiff_eq_self (union_subset xu y)]
      have z : insert v Z ⊆ insert v U \ X := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_sdiff.mpr ⟨mem_insert_self _ _,mem⟩
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp ha).1,
          fun e => (mem_sdiff.mp ha).2 (mem_union_left _ e)⟩
      apply extend (added q sdiff_subset) (insert_nonempty _ _) z
      apply grow ((low (k := k) hv y).mpr t)
      intro a ha
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (y ha),
        disjoint_left.mp d.symm ha⟩,?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hz
      · exact hv (y ha)
      exact (mem_sdiff.mp hz).2 (mem_union_right _ ha)

end Retain.Lock

open Finset Retain Retain.Lock in
/-- A game on U with nonempty edges and no k+2 disjoint wins has a disjoint k-packing completing every loser without a preexisting top in the union if and only if it is the restriction of a saturated game on U with one fresh vertex. The extension preserves all old packing predicates and has as many (k+1)-tops as old tops plus old losers. -/
theorem matching_retention_fixed_projection {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (U : Finset V) (v : V) (k : ℕ) (hv : v ∉ U)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H U (k+2)) :
    Fixed H U k ↔ ∃ G, Sat G (insert v U) k ∧
      (∀ X ⊆ U, ∀ j, Pack G X j ↔ Pack H X j) ∧
      total G (insert v U) (k+1) = total H U (k+1) + loss H U := by
  constructor
  · intro f
    have s := lift_sat hv hne hp f
    refine ⟨lift H U v k,s,fun _ h _ => low hv h,?_⟩
    have a : total (lift H U v k) U (k+1) = total H U (k+1) :=
      le_antisymm (cnt_le fun _ h t => (low hv h).mp t) (cnt_le fun _ h t => (low hv h).mpr t)
    have b : loss (lift H U v k) U = loss H U :=
      le_antisymm (cnt_le fun _ h t x => t ((low hv h).mpr x))
        (cnt_le fun _ h t x => t ((low hv h).mp x))
    rw [counted hv s,a,b]
  · rintro ⟨G,s,a,_⟩ X x lose
    obtain ⟨Y,y,d,t,b⟩ := upper hv s X x (fun r => lose ((a _ x _).mp r))
    exact ⟨Y,y,d,(a _ y _).mp t,fun r => b ((a _ (union_subset x y) _).mpr r)⟩
