import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# supermodular_signed_chain_membership

Topic: graphs   Node: db0efd2c3841

Provenance: helper lemma. Finite chain cancellation for the base-polytope valuation of permutation rank records, arXiv:0908.2988, applied to the terminal mass flags of arXiv:2612.02091v1.

For a supermodular integer function g on subsets of a finite set with g(empty)=0, the signed chain recurrence on subsets where g is positive equals one if all values are nonpositive and zero otherwise.
-/

open Finset
namespace BaseBudget
variable {I : Type*} [DecidableEq I]

def chainTerm (bad : Finset I → Prop) [DecidablePred bad] : ℕ → Finset I → ℤ
  | 0,S => if S=∅ then 1 else 0
  | n+1,S => if S=∅ then 1 else if bad S then -(∑ T∈S.powerset.erase S,chainTerm bad n T) else 0

private theorem stable (bad : Finset I → Prop) [DecidablePred bad] (n : ℕ) (S : Finset I)
    (hs : S.card≤n) : chainTerm bad (n+1) S=chainTerm bad n S := by
  induction n generalizing S with
  | zero =>
    have e : S=∅ := card_eq_zero.mp (by omega)
    simp [e,chainTerm]
  | succ n ih =>
    by_cases e : S=∅
    · simp [e,chainTerm]
    by_cases b : bad S
    · simp only [chainTerm,e,if_false,b,if_true,neg_inj]
      apply sum_congr rfl
      intro T h
      have sm := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp (mem_erase.mp h).2) (mem_erase.mp h).1)
      exact ih T (by omega)
    · simp [chainTerm,e,b]

private theorem support (bad : Finset I → Prop) [DecidablePred bad] (n : ℕ) (S : Finset I)
    (h : chainTerm bad n S≠0) : S=∅ ∨ bad S := by
  by_contra! hn
  cases n <;> simp [chainTerm,hn.1.ne_empty,hn.2] at h

private theorem downsum [Fintype I] (bad : Finset I → Prop) [DecidablePred bad]
    (S : Finset I) (h : bad S) (ne : S≠∅) :
    ∑ T∈S.powerset,chainTerm bad (Fintype.card I) T=0 := by
  let n:=Fintype.card I
  have eq := stable bad n S (card_le_univ S)
  rw [chainTerm,if_neg ne,if_pos h] at eq
  rw [←sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : S⊆S)),←eq]
  exact add_neg_cancel _

private theorem grouping [Fintype I] (w : Finset I → ℤ) (M Z : Finset I) (h : M⊆Z) :
    ∑ T∈Z.powerset,w T=∑ U∈Z.powerset,∑ T : Finset I,if T∪M=U then w T else 0 := by
  classical
  rw [sum_comm]
  simp only [sum_ite_eq,mem_powerset,union_subset_iff,h,and_true]
  rw [←sum_filter]
  congr 1
  ext T; simp

theorem cancellation [Fintype I] (bad : Finset I → Prop) [DecidablePred bad] (M : Finset I)
    (empty_ : ¬bad ∅) (m : bad M) (closed_ : ∀ T,bad T → bad (T∪M)) :
    ∑ T : Finset I,chainTerm bad (Fintype.card I) T=0 := by
  classical
  let w:=chainTerm bad (Fintype.card I)
  let f (Z : Finset I):=∑ T : Finset I,if T∪M=Z then w T else 0
  have van (n : ℕ) (Z : Finset I) (bound : Z.card≤n) : f Z=0 := by
    induction n using Nat.strong_induction_on generalizing Z with
    | h n ih =>
      by_cases bz : bad Z ∧ M⊆Z
      · have low := downsum bad Z bz.1 (fun e => empty_ (e ▸ bz.1))
        change ∑ T∈Z.powerset,w T=0 at low
        rw [grouping w M Z bz.2] at low
        change ∑ U∈Z.powerset,f U=0 at low
        rw [←sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : Z⊆Z))] at low
        have a : ∑ U∈Z.powerset.erase Z,f U=0 := by
          apply sum_eq_zero
          intro U hu
          have sm := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp (mem_erase.mp hu).2) (mem_erase.mp hu).1)
          exact ih U.card (by omega) U (le_refl _)
        simpa [a] using low
      · apply sum_eq_zero
        intro T _
        by_cases e : T∪M=Z
        · rw [if_pos e]
          by_contra nw
          have sup := support bad (Fintype.card I) T nw
          have bm : bad (T∪M) := sup.elim (fun h => by simpa [h] using m) (closed_ T)
          exact bz ⟨e ▸ bm,e ▸ subset_union_right⟩
        · exact if_neg e
  have all_ := grouping w M univ (subset_univ M)
  simp only [powerset_univ] at all_
  rw [all_]
  exact sum_eq_zero (fun U _ => van U.card U (le_refl _))
end BaseBudget

open Finset BaseBudget in
theorem supermodular_signed_chain_membership {I : Type*} [DecidableEq I] [Fintype I] (g : Finset I → ℤ) (e : g ∅=0)
    (supermod : ∀ A B,g A+g B≤g (A∪B)+g (A∩B)) :
    ∑ T : Finset I,chainTerm (fun S => 0<g S) (Fintype.card I) T=
      if ∀ S,g S≤0 then 1 else 0 := by
  classical
  by_cases yes : ∀ S,g S≤0
  · rw [if_pos yes]
    rw [sum_eq_single ∅]
    · cases Fintype.card I <;> simp [chainTerm]
    · intro B _ h
      by_contra nz
      exact (support _ _ B nz).elim h (fun b => (not_lt_of_ge (yes B)) b)
    · simp
  · rw [if_neg yes]
    obtain ⟨S,hs⟩ := Classical.not_forall.mp yes
    obtain ⟨M,_,maximal⟩ := exists_max_image (univ : Finset (Finset I)) g univ_nonempty
    have pos : 0<g M := lt_of_lt_of_le (lt_of_not_ge hs) (maximal S (mem_univ _))
    apply cancellation (fun T => 0<g T) M (by simp [e]) pos
    intro T ht
    have h := supermod T M
    have cap := maximal (T∩M) (mem_univ _)
    omega
