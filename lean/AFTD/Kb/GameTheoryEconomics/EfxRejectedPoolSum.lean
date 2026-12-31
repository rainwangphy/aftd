import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_rejected_pool_sum

Topic: fair_division   Node: 2a70ca1ce73d

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N30 of the conditions graph in derivations.md. Add the strict rejections from the same terminal partition.

A full disjoint partition retaining the insider seats except e has one pool slot per outsider and one more. If an agent values each of these slots strictly below p, her value of all goods outside the fixed seats is strictly below the number of pool slots times p.
-/

open Finset

namespace EfxTerminal

def pool {n m : ℕ} (S : Finset (Fin n)) (e : Fin n) (X : EfxReach.Table n m) :=
  Finset.univ.filter fun g => ∀ j ∈ S, j ≠ e → g ∉ X j

end EfxTerminal

theorem efx_rejected_pool_sum {n m : ℕ} (u : Fin n → Fin m → ℝ) (e : Fin n)
    (X Y : EfxReach.Table n m) (S : Finset (Fin n)) (he : e ∈ S)
    (hd : is_partial_allocation Y) (cover : ∀ g, ∃ j, g ∈ Y j)
    (same : ∀ j ∈ S, j ≠ e → Y j = X j) (i : Fin n) (p : ℝ)
    (rej : ∀ j, j = e ∨ j ∉ S → additive_valuation (u i) (Y j) < p) :
    additive_valuation (u i) (EfxTerminal.pool S e X) <
      (((Finset.univ \ S).card : ℝ) + 1) * p := by
  classical
  let J := insert e (univ \ S)
  have mem (j : Fin n) : j ∈ J ↔ j = e ∨ j ∉ S := by simp [J]
  have eq : EfxTerminal.pool S e X = J.biUnion Y := by
    ext g
    constructor
    · intro h
      obtain ⟨j,hj⟩ := cover g
      refine mem_biUnion.mpr ⟨j,(mem j).mpr ?_,hj⟩
      by_cases je : j = e
      · exact Or.inl je
      exact Or.inr fun js => (mem_filter.mp h).2 j js je ((same j js je) ▸ hj)
    · intro h
      obtain ⟨j,hj,hg⟩ := mem_biUnion.mp h
      refine mem_filter.mpr ⟨mem_univ _,fun a ha ae ga => ?_⟩
      have ne : j ≠ a := by
        intro ja
        subst j
        exact ((mem a).mp hj).elim ae (fun hns => hns ha)
      rw [← same a ha ae] at ga
      exact disjoint_left.mp (hd j a ne) hg ga
  have pw : (J : Set (Fin n)).PairwiseDisjoint Y := fun a _ b _ ne => hd a b ne
  have pos : J.Nonempty := ⟨e,(mem e).mpr (Or.inl rfl)⟩
  have fresh : e ∉ univ \ S := by simp [he]
  calc
    additive_valuation (u i) (EfxTerminal.pool S e X) =
        ∑ j ∈ J, additive_valuation (u i) (Y j) := by
      rw [eq]
      exact sum_biUnion (f := u i) pw
    _ < ∑ _j ∈ J, p := sum_lt_sum_of_nonempty pos (fun j hj => rej j ((mem j).mp hj))
    _ = _ := by
      have card : J.card = (univ \ S).card + 1 := card_insert_of_notMem fresh
      rw [sum_const,nsmul_eq_mul,card,Nat.cast_add,Nat.cast_one]
