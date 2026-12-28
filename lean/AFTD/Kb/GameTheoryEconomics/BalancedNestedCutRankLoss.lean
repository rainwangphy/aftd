import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_nested_cut_rank_loss

Topic: fair_division   Node: 374475ffb653

Provenance: helper lemma. OP-3985, IN-3145. Balanced Fair Division, arXiv:2612.29275, Theorems 2–3 and §7. Toward balanced_ef_one_one_arbitrary_valuations_exists. The paper covers identical preferences and prime-power populations. A test of the route through saturated cut packings.

For any two different slot labels x,y out of n and q at least four, on nq items there are two nondecreasing valuations u into {0,1} and v into {0,1,2}. Some complete balanced partition gives v-value two at x and one at y, with u-value one everywhere else. But in any complete balanced partition with v-value two at a and u-value one outside a and one further slot b, v strictly prefers a to every other slot even after arbitrary deletions of up to one item from each of the two slots.
-/

set_option maxHeartbeats 1400000
open Finset BDel
namespace LevelTrap
variable {n q m : ℕ}
lemma sizes (σ : Fin (n*q) → Fin n) (h : balanced σ) (a : Fin n) :
    (bundle_of σ a).card = q := by
  have total : ∑ i, (bundle_of σ i).card = ∑ _i : Fin n, q := by
    have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (n*q))))
      (f := σ) (t := (univ : Finset (Fin n))) (by intro i _; exact mem_univ _)
    simpa [bundle_of] using hsum.symm
  rcases lt_trichotomy (bundle_of σ a).card q with lo | eq | hi
  · have u : ∑ i, (bundle_of σ i).card < ∑ _i : Fin n, q := by
      apply sum_lt_sum
      · intro i _
        have := h i a
        omega
      exact ⟨a,mem_univ _,lo⟩
    exact (ne_of_lt u total).elim
  · exact eq
  have u : ∑ _i : Fin n, q < ∑ i, (bundle_of σ i).card := by
    apply sum_lt_sum
    · intro i _
      have := h a i
      omega
    exact ⟨a,mem_univ _,hi⟩
  exact (ne_of_lt u total.symm).elim

lemma apart {σ : Fin m → Fin n} {i j : Fin n} (h : i ≠ j) :
    Disjoint (bundle_of σ i) (bundle_of σ j) :=
  disjoint_left.mpr fun _ h₁ h₂ => h ((bmem.mp h₁).symm.trans (bmem.mp h₂))

variable (q : ℕ) (R Z : Finset (Fin m))

noncomputable def two (X : Finset (Fin m)) : ℝ :=
  if q ≤ (X \ (R ∪ Z)).card ∨ q ≤ (X ∩ R).card + 1 then 1 else 0

noncomputable def three (X : Finset (Fin m)) : ℝ :=
  if q ≤ (X ∩ R).card + 1 then 2
  else if Z ⊆ X ∨ q ≤ (X ∩ R).card + 2 then 1 else 0

lemma two_mono : Monotone (two q R Z) := by
  intro X Y h
  have sub : X \ (R ∪ Z) ⊆ Y \ (R ∪ Z) := sdiff_subset_sdiff h (Subset.refl _)
  have pick : X ∩ R ⊆ Y ∩ R := inter_subset_inter h (Subset.refl _)
  have := card_le_card sub
  have := card_le_card pick
  unfold two
  split_ifs <;> norm_num1
  all_goals omega

lemma three_mono : Monotone (three q R Z) := by
  intro X Y h
  have pick : X ∩ R ⊆ Y ∩ R := inter_subset_inter h (Subset.refl _)
  have := card_le_card pick
  have hZ : Z ⊆ X → Z ⊆ Y := fun s => s.trans h
  unfold three
  split_ifs <;> norm_num <;> grind

lemma fail (large : 4 ≤ q) (hr : R.card = q) (hz : Z.card = q) (rz : Disjoint R Z)
    (τ : Fin m → Fin n) (size : ∀ i, (bundle_of τ i).card = q)
    (a b : Fin n) (_ne : a ≠ b)
    (top : three q R Z (bundle_of τ a) = 2)
    (rest : ∀ j, j ≠ a → j ≠ b → two q R Z (bundle_of τ j) = 1)
    (i : Fin n) (ia : i ≠ a) (X Y : Finset (Fin m))
    (hX : near (bundle_of τ i) X) (hY : near (bundle_of τ a) Y) :
    three q R Z X < three q R Z Y := by
  have count : q ≤ (bundle_of τ a ∩ R).card + 1 := by
    unfold three at top
    split_ifs at top <;> first | assumption | norm_num at top
  have small (j : Fin n) (ja : j ≠ a) : (bundle_of τ j ∩ R).card ≤ 1 := by
    have dis : Disjoint (bundle_of τ a ∩ R) (bundle_of τ j ∩ R) :=
      (apart ja.symm).mono inter_subset_left inter_subset_left
    have le := card_le_card (show (bundle_of τ a ∩ R) ∪ (bundle_of τ j ∩ R) ⊆ R from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,hr] at le
    omega
  have other (j) (ja : j ≠ a) (jb : j ≠ b) : Disjoint (bundle_of τ j) (R ∪ Z) := by
    have e := rest j ja jb
    have le : q ≤ (bundle_of τ j \ (R ∪ Z)).card := by
      have := small j ja
      unfold two at e
      split_ifs at e
      · omega
      norm_num at e
    have eq := eq_of_subset_of_card_le (show bundle_of τ j \ (R ∪ Z) ⊆ bundle_of τ j
      from sdiff_subset) ((size j).le.trans le)
    exact disjoint_left.mpr fun x hx he => (mem_sdiff.mp (eq.ge hx)).2 he
  have dec : (bundle_of τ a ∩ R).card ≤ (Y ∩ R).card + 1 := by
    have sub : bundle_of τ a ∩ R ⊆ (Y ∩ R) ∪ (bundle_of τ a \ Y) := by
      intro x hx
      obtain ⟨ha,hR⟩ := mem_inter.mp hx
      by_cases ym : x ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨ym,hR⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨ha,ym⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hY.2 _))
  have low := (card_le_card (show X ∩ R ⊆ bundle_of τ i ∩ R
    from inter_subset_inter hX.1 (Subset.refl _))).trans (small i ia)
  have bot : ¬ q ≤ (X ∩ R).card + 1 := by omega
  have useZ (h : Z ⊆ X) : q ≤ (Y ∩ R).card + 1 := by
    have all := eq_of_subset_of_card_le (h.trans hX.1) ((size i).le.trans hz.ge)
    have ib : i = b := by
      by_contra bad
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Z.card by omega)
      exact disjoint_left.mp (other i ia bad) (hX.1 (h hx)) (mem_union_right _ hx)
    have inc : R ⊆ bundle_of τ a := by
      intro x hx
      rw [bmem]
      by_contra na
      have hx' : x ∈ bundle_of τ (τ x) := bmem.mpr rfl
      by_cases nb : τ x = b
      · rw [← ib] at nb
        rw [nb,← all] at hx'
        exact disjoint_left.mp rz hx hx'
      exact disjoint_left.mp (other _ na nb) hx' (mem_union_left _ hx)
    rw [inter_eq_right.mpr inc, hr] at dec
    exact dec
  unfold three
  split_ifs <;> norm_num <;> grind
end LevelTrap
open LevelTrap

theorem balanced_nested_cut_rank_loss {n q : ℕ} (x y : Fin n) (xy : x ≠ y) (large : 4 ≤ q) :
    ∃ (u v : Finset (Fin (n*q)) → ℝ),
      Monotone u ∧ Monotone v ∧
      (∀ C, u C = 0 ∨ u C = 1) ∧ (∀ C, v C = 0 ∨ v C = 1 ∨ v C = 2) ∧
      (∃ σ : Fin (n*q) → Fin n, balanced σ ∧ v (bundle_of σ x) = 2 ∧
        v (bundle_of σ y) = 1 ∧ ∀ i, i ≠ x → i ≠ y → u (bundle_of σ i) = 1) ∧
      ∀ τ : Fin (n*q) → Fin n, balanced τ → ∀ a b : Fin n, a ≠ b →
        v (bundle_of τ a) = 2 → (∀ j, j ≠ a → j ≠ b → u (bundle_of τ j) = 1) →
        ∀ i, i ≠ a → ∀ X Y, near (bundle_of τ i) X → near (bundle_of τ a) Y →
          v X < v Y := by
  classical
  obtain ⟨σ,bal⟩ := start (Nat.zero_lt_of_lt x.isLt) (n*q)
  let R := bundle_of σ x
  let Z := bundle_of σ y
  have hr : R.card = q := sizes σ bal _
  have hz : Z.card = q := sizes σ bal _
  have rz : Disjoint R Z := apart xy
  refine ⟨two q R Z,three q R Z,two_mono q R Z,three_mono q R Z,?_,?_,?_,?_⟩
  · intro C
    unfold two
    split_ifs <;> simp
  · intro C
    unfold three
    split_ifs <;> simp
  · refine ⟨σ,bal,?_,?_,fun i ix iy => ?_⟩
    · change three q R Z R = 2
      simp [three,hr]
    · change three q R Z Z = 1
      simp [three, disjoint_iff_inter_eq_empty.mp rz.symm, show ¬ q ≤ 1 by omega]
    have dis : Disjoint (bundle_of σ i) (R ∪ Z) := disjoint_union_right.mpr ⟨apart ix,apart iy⟩
    simp [two,sdiff_eq_self_of_disjoint dis,sizes σ bal i]
  exact fun τ bt => fail q R Z large hr hz rz τ (sizes τ bt)
