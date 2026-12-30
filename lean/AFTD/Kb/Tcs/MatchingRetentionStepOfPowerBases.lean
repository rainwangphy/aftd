import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionPowerRows
import AFTD.Kb.Tcs.MatchingRetentionOfPivotBudget
import AFTD.Kb.Tcs.MatchingRetentionPowerFace
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_step_of_power_bases

Topic: combinatorics   Node: b73c06a333b2

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Binary inclusion bases in the interpolation route, experiments 92539 and 92627.

The power deletion step holds if at some site, for every layer j from one through p, there are binom(p,j) pairwise disjoint sets of difference rows each decoding every binary coefficient vector on the complements of the high tops.
-/

namespace Retain.Slice
open Power Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {U W : Finset V} {v : V} {p j : ℕ}

/-- Distinct input bits induce distinct lists of parity sums on these rows. -/
def decodes (C S : Finset (Finset V)) : Prop :=
  Function.Injective (fun f : ↥C → ZMod 2 => fun X : ↥S =>
    ∑ L : ↥C, if L.val ⊆ X.val then f L else 0)

def packs (H : Finset (Finset V)) (U : Finset V) (v : V) (p j : ℕ) : Prop :=
  ∃ A : Fin (p.choose j) → Finset (Finset V),
    (∀ i, A i ⊆ U.powerset.filter (row H U v p j) ∧ decodes (columns H U v p) (A i)) ∧
    ∀ i k, i ≠ k → Disjoint (A i) (A k)

lemma decodes_le {C S : Finset (Finset V)} (d : decodes C S) : C.card ≤ S.card := by
  unfold decodes at d
  have f := Fintype.card_le_of_injective _ d
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_coe] at f
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp f

lemma inc (hv : v ∉ U) (h : packs H U v p j) :
    Vj H U p j ≤ Vj H (insert v U) p j := by
  obtain ⟨A,a,d⟩ := h
  have z : p.choose j * (columns H U v p).card ≤ cnt U (row H U v p j) := by
    have sub : univ.biUnion A ⊆ U.powerset.filter (row H U v p j) :=
      biUnion_subset.mpr fun i _ => (a i).1
    refine le_trans ?_ (card_le_card sub)
    rw [card_biUnion (by intro i _ k _ e; exact d i k e)]
    simpa using sum_le_sum (s := univ) (fun i _ => decodes_le (a i).2)
  have e := matching_retention_power_rows H U v p j hv
  omega

lemma zero (H : Finset (Finset V)) (W : Finset V) (p : ℕ) :
    Vj H W p 0 = 0 := by
  have e : cnt W (keep H W p 0) = total H W p := by
    rw [Budget.reflected]
    refine le_antisymm (cnt_le ?_) (cnt_le ?_)
    · intro X x c
      by_contra b
      apply c.2
      exact ⟨∅,mem_powerset.mpr (empty_subset _),pack_zero,by simpa using b⟩
    · intro X x w
      refine ⟨pack_zero,?_⟩
      rintro ⟨Y,y,_,b⟩
      exact b (grow w (fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
        fun k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1⟩))
  rw [keep_count,e,Nat.choose_zero_right,one_mul,sub_self]
end Retain.Slice

open Finset Retain Retain.Slice Retain.Power in
/-- The power deletion step holds if at some site, for every layer j from one through p, there are binom(p,j) pairwise disjoint sets of difference rows each decoding every binary coefficient vector on the complements of the high tops. -/
theorem matching_retention_step_of_power_bases {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (b : ∃ v ∈ W, ∀ j, 0 < j → j ≤ p → packs H (W.erase v) v p j) :
    Step H W p := by
  obtain ⟨v,hv,a⟩ := b
  refine ⟨v,hv,?_⟩
  unfold sumV
  apply sum_le_sum
  intro j hj
  by_cases e : j = 0
  · rw [e,Retain.Slice.zero,Retain.Slice.zero]
  have h := inc (notMem_erase v W) (a j (Nat.pos_of_ne_zero e)
    (Nat.le_of_lt_succ (mem_range.mp hj)))
  rwa [insert_erase hv] at h
