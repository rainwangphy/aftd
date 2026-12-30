import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionFixedProjection
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_candidate_charge

Topic: combinatorics   Node: 6b0fa6b47ef1

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Cost of the candidate set in the power route, experiments 92375 and 92379.

At parameter k+1 the k-th power gap equals the number of k-packing masks plus the number of winners plus the number of candidates, less the cube size and (k+1) times the top count. A candidate is a loser that makes no new top when combined with any disjoint k-packing.
-/

namespace Retain.Lock
open Finset Retain.Power
open scoped Classical
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {U X : Finset V} {k : ℕ}

def candidate (H : Finset (Finset V)) (U : Finset V) (k : ℕ) (X : Finset V) :=
  ¬ Pack H X 1 ∧ ∀ Y ⊆ U, Disjoint X Y → Pack H Y k → Pack H (X ∪ Y) (k+1)

lemma allows (hx : X ⊆ U) :
    followed H U (k+1) k (U \ X) ↔
      ∃ Y ⊆ U, Disjoint X Y ∧ Pack H Y k ∧ ¬ Pack H (X ∪ Y) (k+1) := by
  have r (Y : Finset V) (y : Y ⊆ U) :
      U \ ((U \ X) \ Y) = X ∪ Y := by
    ext z
    simp only [mem_sdiff,mem_union]
    constructor
    · tauto
    · rintro (h|h)
      · exact ⟨hx h,fun t => t.1.2 h⟩
      · exact ⟨y h,fun t => t.2 h⟩
  constructor
  · rintro ⟨Y,m,a,b⟩
    obtain ⟨y,d⟩ := subset_sdiff.mp (mem_powerset.mp m)
    rw [r _ y] at b
    exact ⟨Y,y,d.symm,a,b⟩
  · rintro ⟨Y,y,d,a,b⟩
    rw [← r _ y] at b
    exact ⟨Y,mem_powerset.mpr (subset_sdiff.mpr ⟨y,d.symm⟩),a,b⟩

lemma exchange (hne : ∀ a ∈ H, a.Nonempty) :
    total H U 1 + cnt U (candidate H U k) + cnt U (followed H U (k+1) k) = 2^U.card := by
  have e : cnt U (followed H U (k+1) k) =
      cnt U (fun X => ¬ Pack H X 1 ∧ ¬ candidate H U k X) := by
    unfold cnt
    rw [card_filter,card_filter]
    refine sum_bij' (fun X _ => U \ X) (fun X _ => U \ X)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx))
      (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)) ?_
    intro X hx
    have eq := allows (H := H) (k := k) (show U \ X ⊆ U from sdiff_subset)
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)] at eq
    refine if_congr (eq.trans ?_) rfl rfl
    constructor
    · rintro ⟨Y,y,d,a,b⟩
      have t : ¬ Pack H (U \ X) 1 := by
        intro w
        apply b
        rw [Nat.add_comm]
        exact join_pack hne w a d
      exact ⟨t,fun c => b (c.2 Y y d a)⟩
    · rintro ⟨t,fail⟩
      by_contra h
      exact fail ⟨t,fun Y y d a => by by_contra b; exact h ⟨Y,y,d,a,b⟩⟩
  have p := cnt_split U (fun X => ¬ Pack H X 1) (candidate H U k)
  have q : cnt U (fun X => ¬ Pack H X 1 ∧ candidate H U k X) =
      cnt U (candidate H U k) :=
    le_antisymm (cnt_le fun _ _ h => h.2) (cnt_le fun _ _ h => ⟨h.1,h⟩)
  rw [q] at p
  rw [e,Nat.add_assoc,p]
  unfold total cnt
  rw [card_filter_add_card_filter_not,card_powerset]

end Retain.Lock

open scoped Classical in
open Finset Retain Retain.Power Retain.Lock in
/-- At parameter k+1 the k-th power gap equals the number of k-packing masks plus the number of winners plus the number of candidates, less the cube size and (k+1) times the top count. A candidate is a loser that makes no new top when combined with any disjoint k-packing. -/
theorem matching_retention_candidate_charge {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (U : Finset V) (k : ℕ) (hne : ∀ a ∈ H, a.Nonempty) :
    Vj H U (k+1) k =
      (total H U k : ℤ) + total H U 1 + cnt U (candidate H U k) -
        ((2^U.card : ℕ) : ℤ) - (k+1 : ℕ) * (total H U (k+1) : ℤ) := by
  classical
  have t := exchange (U := U) (k := k) hne
  unfold Vj
  rw [Nat.choose_succ_self_right]
  omega
