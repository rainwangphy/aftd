import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_cut_average

Topic: combinatorics   Node: a8fff4f3b89a

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For every number t of cuts there exists a positive integer C uniform in d and any finite type α. Suppose every one-coordinate exit from a set A of pairs of a label of α and a nondecreasing profile in 0 through d lands in B. Some subset H of the labels predicts membership in A with at most C times the size of B errors among all label and profile pairs.
-/

set_option maxHeartbeats 900000

namespace UGapCuts
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {d t : ℕ}

/-- Entries changed by copying the section at x to every profile. -/
def changes (A : Finset (α × Profile d t)) (x : Profile d t) :
    Finset (α × Profile d t) :=
  univ.filter fun p => ¬ (p ∈ A ↔ (p.1,x) ∈ A)

lemma changes_le (A : Finset (α × Profile d t)) (x : Profile d t) :
    (changes A x).card ≤
      ((Cross A).filter fun p => p.2.2 = x).card +
      ((Cross A).filter fun p => p.2.1 = x).card := by
  let L := (Cross A).filter fun p => p.2.2 = x
  let R := (Cross A).filter fun p => p.2.1 = x
  let left (p : α × Profile d t × Profile d t) := (p.1,p.2.1)
  let right (p : α × Profile d t × Profile d t) := (p.1,p.2.2)
  have sub : changes A x ⊆ L.image left ∪ R.image right := by
    rintro ⟨a,y⟩ h
    have bad : ¬ ((a,y) ∈ A ↔ (a,x) ∈ A) := (mem_filter.mp h).2
    apply mem_union.mpr
    by_cases hy : (a,y) ∈ A
    · have hx : (a,x) ∉ A := fun hx => bad (iff_of_true hy hx)
      have cross : (a,y,x) ∈ Cross A := mem_filter.mpr ⟨mem_univ _,hy,hx⟩
      exact Or.inl (mem_image.mpr ⟨(a,y,x),mem_filter.mpr ⟨cross,rfl⟩,rfl⟩)
    · have hx : (a,x) ∈ A := by
        by_contra hn
        exact bad (iff_of_false hy hn)
      have cross : (a,x,y) ∈ Cross A := mem_filter.mpr ⟨mem_univ _,hx,hy⟩
      exact Or.inr (mem_image.mpr ⟨(a,x,y),mem_filter.mpr ⟨cross,rfl⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

lemma changes_sum (A : Finset (α × Profile d t)) :
    (∑ x, (changes A x).card) ≤ 2 * (Cross A).card := by
  refine (sum_le_sum (s := univ) (fun x _ => changes_le A x)).trans ?_
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter,
    sum_card_fiberwise_eq_card_filter]
  simp [two_mul]

lemma choose_section (A : Finset (α × Profile d t)) (k : ℕ)
    (h : (Cross A).card ≤ k * Fintype.card (Profile d t)) :
    ∃ x, (changes A x).card ≤ 2*k := by
  letI : Nonempty (Profile d t) := ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  obtain ⟨x,_,least⟩ := (univ : Finset (Profile d t)).exists_min_image
    (fun y => (changes A y).card) univ_nonempty
  refine ⟨x, Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := Profile d t))⟩
  calc
    (changes A x).card * Fintype.card (Profile d t) =
        ∑ _y : Profile d t, (changes A x).card := by
          rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ y, (changes A y).card := sum_le_sum fun y hy => least y hy
    _ ≤ 2 * (Cross A).card := changes_sum A
    _ ≤ 2 * (k * Fintype.card (Profile d t)) := Nat.mul_le_mul_left _ h
    _ = 2*k * Fintype.card (Profile d t) := (Nat.mul_assoc _ _ _).symm

end
end UGapCuts

open scoped Classical

theorem ulam_cut_average :
    ∀ t : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ (d : ℕ) (α : Type) [Fintype α] (A B : Finset (α × UGapCuts.Profile d t)),
    (∀ a x y, (a,x) ∈ A → (a,y) ∉ A → UGapCuts.Near x y → (a,y) ∈ B) →
    ∃ H : Finset α, (Finset.univ.filter (fun p : α × UGapCuts.Profile d t =>
      ¬ (p ∈ A ↔ p.1 ∈ H))).card ≤ C * B.card := by
  intro t
  obtain ⟨C,hC,bound⟩ := ulam_cut_path_bound t
  refine ⟨2*C, Nat.mul_pos (by decide) hC, ?_⟩
  intro d α _ A B rule
  obtain ⟨x,hx⟩ := UGapCuts.choose_section A (C*B.card) (bound d α A B rule)
  refine ⟨Finset.univ.filter (fun a => (a,x) ∈ A), ?_⟩
  simpa only [UGapCuts.changes, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.mul_assoc] using hx
