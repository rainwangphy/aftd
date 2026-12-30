import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable

/-!
# efc_subsidies_realize_split_constraints

Topic: fair_division   Node: c817d92659ad

Provenance: original. Related work: OP-4563, IN-3510, related to arXiv:2610.14994. Exact realization of split constraints for arbitrary indexed partitions. Compare the path obstruction path_one_outlier_efc_swap_gap, and arXiv:2610.14994 Theorem 5.1. Experiment 93691.

Let n be at least two. For n specified subsets of a finite ground set of goods, each of size greater than a natural deletion budget c, with two distinct indexed sets having a nonempty intersection, there is a normalized monotone valuation profile for n agents taking only the values zero, one and three with this property. For each complete allocation P, there is a permutation of the owners giving an EFc and envy-freeable allocation exactly when no bundle of P contains any one of the specified sets.
-/

set_option maxHeartbeats 1000000
namespace SplitConstraints
open Finset
noncomputable section
variable {n m c : ℕ}
abbrev Lot (m : ℕ) := Finset (Fin m)

lemma trim {E S : Lot m} (large : c < E.card) (miss : ¬ E ⊆ S) :
    ∃ R ⊆ S, R.card ≤ c ∧ c < (E \ (S \ R)).card := by
  classical
  obtain ⟨x,hx,absent⟩ := not_subset.mp miss
  obtain ⟨T,te,t⟩ := exists_subset_card_eq (show c ≤ (E.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  refine ⟨S ∩ T,inter_subset_left,(card_le_card inter_subset_right).trans t.le,?_⟩
  have u : insert x T ⊆ E \ (S \ (S ∩ T)) := by
    intro y hy
    rcases mem_insert.mp hy with h|h
    · subst y
      exact mem_sdiff.mpr ⟨hx,fun z => absent (mem_sdiff.mp z).1⟩
    · refine mem_sdiff.mpr ⟨(mem_erase.mp (te h)).2,fun z => ?_⟩
      exact (mem_sdiff.mp z).2 (mem_inter.mpr ⟨(mem_sdiff.mp z).1,h⟩)
  have l := card_le_card u
  rw [card_insert_of_notMem (show x ∉ T from fun h => (mem_erase.mp (te h)).1 rfl),t] at l
  exact l

variable (E : Fin n → Lot m) (c : ℕ)
def score (i : Fin n) (S : Lot m) : ℝ :=
  if E (finRotate n i) ⊆ S then 3 else if (E i \ S).card ≤ c then 1 else 0

lemma mono (i : Fin n) {S T : Lot m} (h : S ⊆ T) :
    score E c i S ≤ score E c i T := by
  have u : E (finRotate n i) ⊆ S → E (finRotate n i) ⊆ T := fun t => t.trans h
  have v : (E i \ T).card ≤ (E i \ S).card :=
    card_le_card (fun _ x => mem_sdiff.mpr ⟨(mem_sdiff.mp x).1,fun w => (mem_sdiff.mp x).2 (h w)⟩)
  unfold score
  split_ifs <;> norm_num
  all_goals first | omega | grind

lemma zero (size : ∀ i, c < (E i).card) (i : Fin n) : score E c i ∅ = 0 := by
  have h : ¬ E (finRotate n i) ⊆ ∅ := fun t => by
    have a := card_le_card t
    rw [card_empty] at a
    exact (not_le_of_gt (size _)) (a.trans (Nat.zero_le _))
  rw [score,if_neg h,sdiff_empty,if_neg (not_le.mpr (size i))]

lemma all_rows (Q : Fin n → Prop) (step : ∀ i, Q i → Q (finRotate n i))
    (i : Fin n) (h : Q i) (j : Fin n) : Q j := by
  letI : NeZero n := i.neZero
  have u (k : ℕ) : Q ((finRotate n)^[k] i) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ',Function.comp_apply]
      exact step _ ih
  have eq : (finRotate n)^[(j-i).val] i = j := by
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply,add_comm,sub_add_cancel]
  rw [← eq]
  exact u _

lemma forced (hn : 2 ≤ n) (size : ∀ i, c < (E i).card)
    (cross : ∃ a b, a ≠ b ∧ ∃ x, x ∈ E a ∧ x ∈ E b)
    (A : Fin m → Fin n) (fair : allocation_is_efc c (score E c) A)
    (paid : allocation_is_envy_freeable (score E c) A) :
    ∀ i j, ¬ E i ⊆ allocation_bundle A j := by
  let B := allocation_bundle A
  let Q (i : Fin n) := E (finRotate n i) ⊆ B i
  have step (i : Fin n) (q : Q i) : Q (finRotate n i) := by
    let j := finRotate n i
    have ne : i ≠ j := by
      letI : NeZero n := i.neZero
      change i ≠ finRotate n i
      rw [finRotate_apply]
      intro a
      have l : (0 : Fin n) = 1 := add_left_cancel ((add_zero i).trans a)
      have r := congrArg Fin.val l
      simp only [Fin.val_zero,Fin.val_one'] at r
      rw [Nat.mod_eq_of_lt hn] at r
      omega
    have dis : Disjoint (E j) (B j) := by
      apply disjoint_left.mpr
      intro x y z
      exact ne (((mem_filter.mp (q y)).2).symm.trans (mem_filter.mp z).2)
    obtain ⟨R,_,card,le⟩ := fair j i
    have b : (E j \ (B i \ R)).card ≤ c := by
      apply le_trans _ card
      apply card_le_card
      intro x hx
      by_contra nx
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨q (mem_sdiff.mp hx).1,nx⟩)
    change score E c j (B i \ R) ≤ score E c j (B j) at le
    change E (finRotate n j) ⊆ B j
    by_contra bad
    have d : E j \ B j = E j := by
      ext x
      exact ⟨fun h => (mem_sdiff.mp h).1,fun h => mem_sdiff.mpr ⟨h,disjoint_left.mp dis h⟩⟩
    have e : score E c j (B j) = 0 := by rw [score,if_neg bad,d,if_neg (not_le.mpr (size j))]
    rw [e] at le
    rw [score,if_pos b] at le
    split at le <;> norm_num at le
  have none (i : Fin n) : ¬ Q i := by
    intro u
    obtain ⟨a,b,ne,x,ha,hb⟩ := cross
    have v (l : Fin n) : E l ⊆ B ((finRotate n).symm l) := by
      have t := all_rows Q step i u ((finRotate n).symm l)
      unfold Q at t
      rwa [Equiv.apply_symm_apply] at t
    exact ne ((finRotate n).symm.injective (((mem_filter.mp (v a ha)).2).symm.trans
      (mem_filter.mp (v b hb)).2))
  obtain ⟨p,_,pref⟩ := paid
  have small (i : Fin n) : score E c i (B i) ≤ 1 := by
    rw [score,if_neg (none i)]
    split <;> norm_num
  intro l j u
  let i := (finRotate n).symm l
  have big : score E c i (B j) = 3 := by
    have full : E (finRotate n i) ⊆ B j := by simpa only [i, Equiv.apply_symm_apply] using u
    rw [score,if_pos full]
  have z : 0 ≤ score E c j (B i) := by unfold score; split_ifs <;> norm_num
  have a := pref i j
  have b := pref j i
  change score E c i (B j) + p j ≤ score E c i (B i) + p i at a
  change score E c j (B i) + p i ≤ score E c j (B j) + p j at b
  linarith only [a,b,big,z,small i,small j]

end
end SplitConstraints

open Finset in
/-- Let n be at least two. For n specified subsets of a finite ground set of goods, each of size greater than a natural deletion budget c, with two distinct indexed sets having a nonempty intersection, there is a normalized monotone valuation profile for n agents taking only the values zero, one and three with this property. For each complete allocation P, there is a permutation of the owners giving an EFc and envy-freeable allocation exactly when no bundle of P contains any one of the specified sets. -/
theorem efc_subsidies_realize_split_constraints {n m c : ℕ} (hn : 2 ≤ n)
    (E : Fin n → Finset (Fin m)) (size : ∀ i, c < (E i).card)
    (cross : ∃ a b, a ≠ b ∧ ∃ x, x ∈ E a ∧ x ∈ E b) :
    ∃ v : Fin n → Finset (Fin m) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
        ∀ S, v i S = 0 ∨ v i S = 1 ∨ v i S = 3) ∧
      ∀ P : Fin m → Fin n,
        (∀ i j, ¬ E i ⊆ allocation_bundle P j) ↔
          ∃ π : Equiv.Perm (Fin n), allocation_is_efc c v (π ∘ P) ∧
            allocation_is_envy_freeable v (π ∘ P) := by
  classical
  let v := SplitConstraints.score E c
  refine ⟨v,?_,?_⟩
  · intro i
    have z := SplitConstraints.zero E c size i
    refine ⟨z,⟨le_of_eq z.symm,fun S T h => SplitConstraints.mono E c i h⟩,?_⟩
    intro S
    unfold v SplitConstraints.score
    split_ifs <;> simp
  intro P
  have fiber (π : Equiv.Perm (Fin n)) (j : Fin n) :
      allocation_bundle (π ∘ P) j = allocation_bundle P (π.symm j) := by
    ext x
    simp [allocation_bundle,Equiv.eq_symm_apply]
  constructor
  · intro splitP
    obtain ⟨π,p,nn,pr⟩ := PersonalTop.reassign P v
    refine ⟨π.symm,?_,p,nn,?_⟩
    · intro i j
      simp only [fiber,Equiv.symm_symm]
      obtain ⟨R,r,t,z⟩ := SplitConstraints.trim (size i) (splitP i (π j))
      refine ⟨R,r,t,?_⟩
      have no : ¬ E (finRotate n i) ⊆ allocation_bundle P (π j) \ R :=
        fun l => splitP _ _ (l.trans sdiff_subset)
      have e : v i (allocation_bundle P (π j) \ R) = 0 := by
        unfold v
        rw [SplitConstraints.score,if_neg no,if_neg (not_le.mpr z)]
      rw [e]
      unfold v SplitConstraints.score
      split_ifs <;> norm_num
    intro i j
    simpa only [fiber,Equiv.symm_symm] using pr i j
  rintro ⟨π,fair,pay⟩ i j
  have b := SplitConstraints.forced E c hn size cross (π ∘ P) fair pay i (π j)
  rwa [fiber,Equiv.symm_apply_apply] at b
