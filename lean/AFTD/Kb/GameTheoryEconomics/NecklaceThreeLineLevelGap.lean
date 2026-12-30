import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# necklace_three_line_level_gap

Topic: fair_division   Node: d880d0f8ef5a

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.1. Variant of the suggested gap-free common-level property allowing arbitrary line partitions up to the conjectured budget.

For the single-color nine-bead line with values in order 2,3,2,2,1,1,0,0,0, a real q lies between the total minus the largest value and the total inclusive for every bundle of some allocation into three bundles of size three with at most four cuts if and only if q equals 2 or 3.
-/

namespace LineGap
open Finset

def val : Fin 9 → ℕ := ![2,3,2,2,1,1,0,0,0]
abbrev Word := Fin 9 → Fin 3

def tot (s : Word) (j : Fin 3) := ∑ i ∈ bundle_of s j, val i
def lo (s : Word) (j : Fin 3) := tot s j - (bundle_of s j).sup val

def reaches (s : Word) (q : ℝ) : Prop :=
  open_necklace_cuts s ≤ 4 ∧ ∀ j,
    (bundle_of s j).card = 3 ∧ (lo s j : ℝ) ≤ q ∧ q ≤ tot s j

def changeCost (x y : Fin 3) : ℕ := if x ≠ y then 1 else 0

def count (a b c d e f j : Fin 3) : ℕ :=
  (if a = j then 1 else 0) + (if b = j then 1 else 0) +
  (if c = j then 1 else 0) + (if d = j then 1 else 0) +
  (if e = j then 1 else 0) + (if f = j then 1 else 0)

def score (a b c d e f j : Fin 3) : ℕ :=
  (if a = j then 2 else 0) + (if b = j then 3 else 0) +
  (if c = j then 2 else 0) + (if d = j then 2 else 0) +
  (if e = j then 1 else 0) + (if f = j then 1 else 0)

/-- Only the second bead is worth more than two. -/
def bound (b j : Fin 3) : ℕ := if b = j then 3 else 2

def needed (a b c d e f j : Fin 3) : ℕ :=
  if f ≠ j ∧ count a b c d e f j < 3 then 1 else 0

def price (a b c d e f : Fin 3) : ℕ :=
  changeCost a b + changeCost b c + changeCost c d +
    changeCost d e + changeCost e f +
    (needed a b c d e f 0 + needed a b c d e f 1 + needed a b c d e f 2)

def visit (f g h i j : Fin 3) : ℕ :=
  if f ≠ j ∧ (g = j ∨ h = j ∨ i = j) then 1 else 0

/-- Each distinct owner newly visited in the final three positions costs a change. -/
lemma visits : ∀ f g h i : Fin 3,
    visit f g h i 0 + visit f g h i 1 + visit f g h i 2 ≤
    changeCost f g + changeCost g h + changeCost h i := by
  decide +kernel

/- The six nonzero positions determine the value inequalities. The final
three enter the search only through the lower bound on their cut cost. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma prefixes : ∀ a b c d e f : Fin 3, price a b c d e f ≤ 4 →
    (∃ j, bound b j + 2 ≤ score a b c d e f j) ∧
    (∃ j, score a b c d e f j ≤ 3) ∧
    ((∃ j, score a b c d e f j ≤ 2) ∨
      (∃ j, bound b j + 3 ≤ score a b c d e f j)) := by
  decide +kernel

lemma score_eq (s : Word) (j : Fin 3) :
    score (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) j = tot s j := by
  rw [tot, bundle_of, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ = (if s 0 = j then 2 else 0) + ((if s 1 = j then 3 else 0) +
    ((if s 2 = j then 2 else 0) + ((if s 3 = j then 2 else 0) +
    ((if s 4 = j then 1 else 0) + ((if s 5 = j then 1 else 0) +
    ((if s 6 = j then 0 else 0) + ((if s 7 = j then 0 else 0) +
    (if s 8 = j then 0 else 0))))))))
  simp [score, Nat.add_assoc]

lemma card_eq (s : Word) (j : Fin 3) :
    (bundle_of s j).card =
      count (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) j +
       (if s 6 = j then 1 else 0) + (if s 7 = j then 1 else 0) +
       (if s 8 = j then 1 else 0) := by
  calc
    _ = ∑ x : Fin 9, if s x = j then (1 : ℕ) else 0 := by simp [bundle_of]
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, count, Nat.add_assoc] <;> rfl

lemma cut_eq (s : Word) : open_necklace_cuts s =
    changeCost (s 0) (s 1) + changeCost (s 1) (s 2) + changeCost (s 2) (s 3) +
    changeCost (s 3) (s 4) + changeCost (s 4) (s 5) + changeCost (s 5) (s 6) +
    changeCost (s 6) (s 7) + changeCost (s 7) (s 8) := by
  calc
    _ = ∑ i : Fin 9,
        if (if h : i.val + 1 < 9 then s i ≠ s ⟨i.val+1,h⟩ else false)
        then (1 : ℕ) else 0 := by simp [open_necklace_cuts]
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Nat.add_assoc]
      change _ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + (0 : ℕ)))))))) = _
      rw [Nat.add_zero] <;> rfl

lemma price_le (s : Word) (hs : ∀ j, (bundle_of s j).card = 3) :
    price (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) ≤ open_necklace_cuts s := by
  have need (j : Fin 3) :
      needed (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) j ≤ visit (s 5) (s 6) (s 7) (s 8) j := by
    have h := hs j
    rw [card_eq] at h
    unfold needed visit
    split_ifs with a b
    · exact le_rfl
    · have g : s 6 ≠ j := fun e => b ⟨a.1,Or.inl e⟩
      have k : s 7 ≠ j := fun e => b ⟨a.1,Or.inr (Or.inl e)⟩
      have i : s 8 ≠ j := fun e => b ⟨a.1,Or.inr (Or.inr e)⟩
      simp [g,k,i] at h
      omega
    all_goals exact Nat.zero_le _
  have lower := (Nat.add_le_add (Nat.add_le_add (need 0) (need 1)) (need 2)).trans
    (visits (s 5) (s 6) (s 7) (s 8))
  rw [cut_eq]
  unfold price
  omega

lemma max_le (s : Word) (j : Fin 3) : (bundle_of s j).sup val ≤ bound (s 1) j := by
  apply Finset.sup_le
  intro x hx
  have hx' : s x = j := (Finset.mem_filter.mp hx).2
  by_cases h : x = 1
  · subst x
    rw [bound, if_pos hx']
    exact le_rfl
  have h₂ : ∀ i : Fin 9, i ≠ 1 → val i ≤ 2 := by decide
  exact (h₂ x h).trans (by unfold bound; split <;> decide)

lemma only_levels (s : Word) (q : ℝ) (h : reaches s q) : q = 2 ∨ q = 3 := by
  have p := price_le s (fun j => (h.2 j).1)
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,alt⟩ := prefixes _ _ _ _ _ _ (p.trans h.1)
  have low (j : Fin 3) (d : ℕ)
      (hd : bound (s 1) j + d ≤ score (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) j) :
      (d : ℝ) ≤ q := by
    rw [score_eq] at hd
    have hm := max_le s j
    have hle : d ≤ lo s j := by unfold lo; omega
    exact (Nat.cast_le.mpr hle).trans (h.2 j).2.1
  have high (j : Fin 3) (d : ℕ)
      (hd : score (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) j ≤ d) :
      q ≤ (d : ℝ) := by
    rw [score_eq] at hd
    exact (h.2 j).2.2.trans (Nat.cast_le.mpr hd)
  rcases alt with ⟨k,hk⟩ | ⟨k,hk⟩
  · left
    simpa using (high k 2 hk).antisymm (low i 2 hi)
  · right
    simpa using (high j 3 hj).antisymm (low k 3 hk)

theorem four_line_levels (q : ℝ) : (∃ s : Word, reaches s q) ↔ q = 2 ∨ q = 3 := by
  constructor
  · rintro ⟨s,h⟩
    exact only_levels s q h
  · have cert (s : Word) (k : ℕ) (h : open_necklace_cuts s ≤ 4 ∧ ∀ j,
        (bundle_of s j).card = 3 ∧ lo s j ≤ k ∧ k ≤ tot s j) : reaches s (k : ℝ) := by
      exact ⟨h.1,fun j => ⟨(h.2 j).1,Nat.cast_le.mpr (h.2 j).2.1,Nat.cast_le.mpr (h.2 j).2.2⟩⟩
    rintro (rfl | rfl)
    · refine ⟨![0,0,1,1,2,2,2,0,1],?_⟩
      simpa using cert ![0,0,1,1,2,2,2,0,1] 2 (by decide +kernel)
    · refine ⟨![0,1,2,2,2,0,0,1,1],?_⟩
      simpa using cert ![0,1,2,2,2,0,0,1,1] 3 (by decide +kernel)

end LineGap

theorem necklace_three_line_level_gap (q : ℝ) :
    (∃ s : LineGap.Word, LineGap.reaches s q) ↔ q = 2 ∨ q = 3 := by exact LineGap.four_line_levels q
