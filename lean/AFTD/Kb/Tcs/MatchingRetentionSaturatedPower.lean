import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_saturated_power

Topic: combinatorics   Node: a29772039010

Provenance: helper lemma. IN-3377, OP-4566. First deletion in the blocker route for arXiv:1801.05471 Conjecture 3, after experiments 91710 and 91789.

On a saturated rank-two ground W, deleting any site gives a restricted ground U whose first power gap at parameter two is exactly half that on W. The full gap equals the cube size less four times the number of tops.
-/

namespace Retain.Power
open Finset
open scoped Classical

lemma saturated_slice {V : Type} [DecidableEq V] {H : Finset (Finset V)}
    {W U : Finset V} (v : V) (hne : ∀ a ∈ H, a.Nonempty)
    (hp : ¬ Pack H W 3) (hs : ∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) 2)
    (hu : U ⊆ W) (hw : W \ U ⊆ {v}) :
    Vj H U 2 1 = ((2 ^ U.card : ℕ) : ℤ) -
      2 * (cnt U (fun X => Pack H ((W \ U) ∪ X) 2) : ℤ) - 2 * (total H U 2 : ℤ) := by
  have dual {Y : Finset V} (hy : Y ⊆ W) : Pack H (W \ Y) 2 ↔ ¬ Pack H Y 1 :=
    ⟨fun a b => hp (grow (join_pack hne a b disjoint_sdiff_self_left)
      (union_subset sdiff_subset hy)),hs Y hy⟩
  have block {Y : Finset V} (hy : Y ⊆ U) :
      ¬ Pack H (U \ Y) 2 ↔ Pack H ((W \ U) ∪ Y) 1 := by
    have h := not_congr (dual (show W \ (U \ Y) ⊆ W from sdiff_subset))
    rw [Finset.sdiff_sdiff_eq_self (show U \ Y ⊆ W from sdiff_subset.trans hu),
      not_not, Finset.sdiff_sdiff_eq_sdiff_union (hy.trans hu)] at h
    exact h
  have c : total H U 1 + cnt U (fun X => Pack H ((W \ U) ∪ X) 2) = 2 ^ U.card := by
    have e : cnt U (fun X => Pack H ((W \ U) ∪ X) 2) = cnt U (fun X => ¬ Pack H X 1) := by
      unfold cnt
      rw [card_filter,card_filter]
      refine sum_bij' (fun X _ => U \ X) (fun X _ => U \ X)
        (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
        (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx))
        (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)) ?_
      intro X hx
      have h := dual (show U \ X ⊆ W from sdiff_subset.trans hu)
      rw [Finset.sdiff_sdiff_eq_sdiff_union ((mem_powerset.mp hx).trans hu)] at h
      exact if_congr h rfl rfl
    rw [e]
    unfold total cnt
    rw [card_filter_add_card_filter_not,card_powerset]
  have f : cnt U (followed H U 2 1) = cnt U (fun X => Pack H ((W \ U) ∪ X) 2) := by
    unfold cnt
    refine congrArg Finset.card (filter_congr ?_)
    intro X hx
    have xu := mem_powerset.mp hx
    have rm {A : Finset V} (a : A ⊆ X) :
        ((W \ U) ∪ X) \ A = (W \ U) ∪ (X \ A) := by
      have d : Disjoint (W \ U) A := Disjoint.mono_right (a.trans xu) disjoint_sdiff_self_left
      rw [union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint d]
    constructor
    · rintro ⟨A,a,r,b⟩
      have ax := mem_powerset.mp a
      have t := (block (show X \ A ⊆ U from sdiff_subset.trans xu)).mp b
      rw [← rm ax] at t
      exact grow (join_pack hne r t disjoint_sdiff_self_right)
        (union_subset (ax.trans subset_union_right) sdiff_subset)
    · intro t
      obtain ⟨A,a,r,b,q⟩ := Reserve.cut_off (j := 1) hne v t (by decide)
      have ax : A ⊆ X := by
        intro i hi
        exact (mem_union.mp (a hi)).resolve_left
          (fun k => q (by decide) ((mem_singleton.mp (hw k)) ▸ hi))
      rw [rm ax] at b
      exact ⟨A,mem_powerset.mpr ax,r,(block (sdiff_subset.trans xu)).mpr b⟩
  unfold Vj
  rw [f,show Nat.choose 2 1 = 2 by decide]
  omega

end Retain.Power

open Finset Retain Retain.Power in
/-- On a saturated rank-two ground W, deleting any site gives a restricted ground U whose first power gap at parameter two is exactly half that on W. The full gap equals the cube size less four times the number of tops. -/
theorem matching_retention_saturated_power {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (U W : Finset V) (v : V) (hv : v ∉ U) (hw : W = insert v U)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W 3)
    (hs : ∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) 2) :
    2 * Vj H U 2 1 = Vj H W 2 1 ∧
      Vj H W 2 1 = ((2 ^ W.card : ℕ) : ℤ) - 4 * (total H W 2 : ℤ) := by
  subst W
  have l := saturated_slice v hne hp hs (subset_insert v U) (by simp [hv])
  have r := saturated_slice v hne hp hs (Subset.refl _) (by simp)
  simp only [insert_sdiff_cancel hv,singleton_union] at l
  simp only [Finset.sdiff_self,empty_union] at r
  have t : total H (insert v U) 2 = total H U 2 + cnt U (fun X => Pack H (insert v X) 2) :=
    cnt_insert hv (fun X => Pack H X 2)
  rw [card_insert_of_notMem hv,pow_succ] at r ⊢
  simp only [total] at t r l ⊢
  omega
