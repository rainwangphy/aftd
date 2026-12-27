import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainTailSeparation
import AFTD.Kb.Tcs.BalancedChainBoxVolume

/-!
# balanced_chain_joint_mass

Topic: combinatorics   Node: afe44826db55

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. For simultaneous tests of several nested even ranks, use their disjoint differences. See experiment 84115.

Take a finite set of environments for independent positive signs in disjoint blocks j with 2m(j) sites each and all probabilities in [1/4,3/4]. For any two different environments suppose there is a block and a step a with 4m(j)a at least one for which all absolute changes in that block are at most 32a and, in some orientation, all but at most m(j)/100000 site probabilities in the block increase by at least a. The sum over environments of the products of the exact half-count masses is at most 2048 to the number of blocks.
-/

open Finset in
theorem balanced_chain_mass_total {α : Type} [Fintype α] [DecidableEq α]
    (v : α → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (T : Finset (Finset α)) :
    (0 : ℝ) ≤ ∑ S ∈ T, ∏ i, (if i ∈ S then v i else 1-v i) := by
  apply sum_nonneg
  intro S _
  apply prod_nonneg
  intro i _
  split
  · exact (hv i).1
  · exact sub_nonneg.mpr (hv i).2

open Finset in
theorem balanced_chain_mass_cap {α : Type} [Fintype α] [DecidableEq α]
    (v : α → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (T : Finset (Finset α)) :
    (∑ S ∈ T, ∏ i, (if i ∈ S then v i else 1-v i)) ≤ (1 : ℝ) := by
  calc
    _ ≤ ∑ S : Finset α, ∏ i, (if i ∈ S then v i else 1-v i) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ T)
      intro S _ _
      apply prod_nonneg
      intro i _
      split
      · exact (hv i).1
      · exact sub_nonneg.mpr (hv i).2
    _ = ∑ S : Finset α, (∏ i ∈ S, v i) * ∏ i ∈ Sᶜ, (1-v i) := by
      refine sum_congr rfl ?_
      intro S _
      rw [← prod_mul_prod_compl S (fun i => if i ∈ S then v i else 1-v i)]
      apply congrArg₂ (· * ·)
      · exact prod_congr rfl fun i hi => if_pos hi
      · exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)
    _ = ∏ i, (v i + (1-v i)) := (Fintype.prod_add v (fun i => 1-v i)).symm
    _ = 1 := by
      have unit (i : α) : v i + (1-v i) = 1 := by ring
      simp [unit]

open Finset in
set_option maxHeartbeats 2100000 in
theorem balanced_chain_joint_mass {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (E : Finset α) (m : ι → ℕ) (hm : ∀ j, 0 < m j)
    (p : α → (j : ι) → Fin (2*m j) → ℝ)
    (bounds : ∀ x ∈ E, ∀ j i, 1/4 ≤ p x j i ∧ p x j i ≤ 3/4)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
      ∃ (j : ι) (a : ℝ), 1 ≤ (4 : ℝ)*m j*a ∧
        (∀ i, |p x j i - p y j i| ≤ 32*a) ∧
        (100000 * (univ.filter (fun i => p y j i - p x j i < a)).card ≤ m j ∨
         100000 * (univ.filter (fun i => p x j i - p y j i < a)).card ≤ m j)) :
    (∑ x ∈ E, ∏ j, ∑ S ∈ univ.filter (fun S : Finset (Fin (2*m j)) => S.card = m j),
      ∏ i, if i ∈ S then p x j i else 1-p x j i) ≤ (2048 : ℝ)^Fintype.card ι := by
  let weight (x : α) (j : ι) (S : Finset (Fin (2*m j))) :=
    ∏ i, if i ∈ S then p x j i else 1-p x j i
  let prob (x : α) (j : ι) :=
    ∑ S ∈ univ.filter (fun S : Finset (Fin (2*m j)) => S.card = m j), weight x j S
  let tail (x : α) (j : ι) :=
    ∑ S ∈ univ.filter (fun S : Finset (Fin (2*m j)) => m j ≤ S.card), weight x j S
  let lo (x : α) (j : ι) := tail x j / 2
  let hi (x : α) (j : ι) := tail x j / 2 + prob x j / 2048
  have coeff (x : α) (hx : x ∈ E) (j : ι) (i) : 0 ≤ p x j i ∧ p x j i ≤ 1 := by
    obtain ⟨l,u⟩ := bounds x hx j i
    constructor <;> linarith only [l,u]
  have box (x : α) (hx : x ∈ E) (j : ι) :
      0 ≤ lo x j ∧ lo x j ≤ hi x j ∧ hi x j ≤ 1 := by
    have pp : 0 ≤ prob x j := balanced_chain_mass_total _ (coeff x hx j) _
    have pt : 0 ≤ tail x j := balanced_chain_mass_total _ (coeff x hx j) _
    have hp : prob x j ≤ 1 := balanced_chain_mass_cap _ (coeff x hx j) _
    have ht : tail x j ≤ 1 := balanced_chain_mass_cap _ (coeff x hx j) _
    unfold hi lo
    constructor
    · linarith
    constructor <;> linarith
  have apart (x : α) (hx : x ∈ E) (y : α) (hy : y ∈ E) (j : ι) (a : ℝ)
      (ha : 1 ≤ (4 : ℝ)*m j*a) (diff : ∀ i, |p x j i - p y j i| ≤ 32*a)
      (few : 100000 * (univ.filter (fun i => p y j i - p x j i < a)).card ≤ m j) :
      hi x j ≤ lo y j := by
    have hp : prob x j ≤ 1024*(tail y j-tail x j) := by
      apply balanced_chain_tail_separation (hm j) (p x j) (p y j) a ha _ few
      intro i
      exact ⟨(bounds x hx j i).1,(bounds x hx j i).2,(bounds y hy j i).1,
        (bounds y hy j i).2,by rw [abs_sub_comm]; exact diff i⟩
    unfold hi lo
    linarith only [hp]
  have distinct (x) (hx : x ∈ E) (y) (hy : y ∈ E) (hne : x ≠ y) :
      ∃ j, hi x j ≤ lo y j ∨ hi y j ≤ lo x j := by
    obtain ⟨j,a,ha,diff,ex⟩ := sep x hx y hy hne
    refine ⟨j,?_⟩
    rcases ex with h|h
    · exact Or.inl (apart x hx y hy j a ha diff h)
    · exact Or.inr (apart y hy x hx j a ha (fun i => by rw [abs_sub_comm]; exact diff i) h)
  have total := balanced_chain_box_volume E lo hi box distinct
  have gap (x : α) (j : ι) : hi x j - lo x j = prob x j / 2048 := by
    unfold hi lo
    ring
  simp only [gap,prod_div_distrib,prod_const,card_univ,← Finset.sum_div] at total
  exact (div_le_one (by positivity : (0:ℝ) < 2048^Fintype.card ι)).mp total
