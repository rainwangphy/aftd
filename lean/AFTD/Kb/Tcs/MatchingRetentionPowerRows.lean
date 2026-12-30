import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionPowerFace
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_power_rows

Topic: combinatorics   Node: c3b6c6d3745e

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Exact row count for the proposed interpolation criterion, experiments 92534 and 92539.

The j-th power gap on U with a fresh site v minus its value on U equals the row count minus binom(p,j) times the column count. The rows are high masks kept at layer j and low masks kept on the large ground but lost on U. The columns are the complements of the high p-packing masks.
-/

namespace Retain.Slice
open Finset Power
open scoped Classical
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {U W X : Finset V} {v : V} {p j : ℕ}

lemma keep_count (H : Finset (Finset V)) (W : Finset V) (p j : ℕ) :
    Vj H W p j = (cnt W (keep H W p j) : ℤ) -
      ((p.choose j * total H W p : ℕ) : ℤ) := by
  have e := cnt_split W (fun X => Pack H X j) (followed H W p j)
  have a : cnt W (fun X => Pack H X j ∧ followed H W p j X) =
      cnt W (followed H W p j) :=
    le_antisymm (cnt_le fun _ _ h => h.2) (cnt_le fun _ _ h => ⟨followed_pack h,h⟩)
  rw [a] at e
  have c : cnt W (keep H W p j) =
      cnt W (fun X => Pack H X j ∧ ¬ followed H W p j X) :=
    le_antisymm (cnt_le fun _ _ h => h) (cnt_le fun _ _ h => h)
  unfold Vj total
  rw [c,← e, Nat.cast_add,add_sub_cancel_left]

lemma keep_grow (sub : U ⊆ W) (h : keep H U p j X) : keep H W p j X := by
  refine ⟨h.1,?_⟩
  rintro ⟨T,t,r,b⟩
  exact h.2 ⟨T,t,r,fun f => b (grow f (sdiff_subset_sdiff_left _ sub))⟩

lemma separate (hv : v ∉ U) (x : X ⊆ U) (h : keep H (insert v U) p j (insert v X))
    (b : keep H (insert v U) p j X) : keep H U p j X := by
  refine ⟨b.1,?_⟩
  rintro ⟨T,t,r,q⟩
  have vt : v ∉ T := fun m => hv (x (mem_powerset.mp t m))
  apply h.2
  refine ⟨T,mem_powerset.mpr ((mem_powerset.mp t).trans (subset_insert _ _)),r,?_⟩
  rwa [insert_sdiff_of_notMem _ vt,insert_sdiff_insert,sdiff_insert_of_notMem hv]

lemma count_rows (H : Finset (Finset V)) (p j : ℕ) (hv : v ∉ U) :
    cnt (insert v U) (keep H (insert v U) p j) =
      cnt U (keep H U p j) + cnt U (row H U v p j) := by
  let L := keep H (insert v U) p j
  let R := keep H U p j
  let A := fun X => L (insert v X)
  let B := fun X => L X ∧ ¬ R X
  have t := cnt_split U L R
  have e : cnt U (fun X => L X ∧ R X) = cnt U R :=
    le_antisymm (cnt_le fun _ _ h => h.2)
      (cnt_le fun _ _ h => ⟨keep_grow (subset_insert _ _) h,h⟩)
  rw [e] at t
  have g : cnt U (row H U v p j) = cnt U A + cnt U B := by
    have a : Disjoint (U.powerset.filter A) (U.powerset.filter B) := by
      rw [disjoint_left]
      intro X h k
      obtain ⟨x,hx⟩ := mem_filter.mp h
      have s := (mem_filter.mp k).2
      exact s.2 (separate hv (mem_powerset.mp x) hx s.1)
    unfold cnt
    rw [← card_union_of_disjoint a]
    refine congrArg Finset.card ?_
    ext X
    simp only [mem_filter,mem_union]
    change (_ ∧ (A X ∨ B X)) ↔ _
    tauto
  rw [cnt_insert hv,g]
  change cnt U L + cnt U A = cnt U R + (cnt U A + cnt U B)
  change cnt U R + cnt U B = cnt U L at t
  omega

lemma columns_card (H : Finset (Finset V)) (U : Finset V) (v : V) (p : ℕ) :
    (columns H U v p).card = cnt U (fun X => Pack H (insert v X) p) := by
  unfold cnt columns
  rw [card_filter,card_filter]
  refine sum_bij' (fun X _ => U \ X) (fun X _ => U \ X)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx))
    (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)) ?_
  intro X _
  rfl
end Retain.Slice

open scoped Classical in
open Finset Retain Retain.Power Retain.Slice in
/-- The j-th power gap on U with a fresh site v minus its value on U equals the row count minus binom(p,j) times the column count. The rows are high masks kept at layer j and low masks kept on the large ground but lost on U. The columns are the complements of the high p-packing masks. -/
theorem matching_retention_power_rows {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (U : Finset V) (v : V) (p j : ℕ) (hv : v ∉ U) :
    Vj H (insert v U) p j - Vj H U p j =
      (cnt U (row H U v p j) : ℤ) - ((p.choose j * (columns H U v p).card : ℕ) : ℤ) := by
  classical
  have a : total H (insert v U) p = total H U p + cnt U (fun X => Pack H (insert v X) p) :=
    cnt_insert hv (fun X => Pack H X p)
  rw [keep_count,keep_count,count_rows H p j hv,a,Nat.mul_add,columns_card]
  omega
