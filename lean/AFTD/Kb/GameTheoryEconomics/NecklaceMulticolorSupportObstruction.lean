import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting

/-!
# necklace_multicolor_support_obstruction

Topic: fair_division   Node: 202b23f59869

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.2. The paper already shows a failure of rounding equal value. The two-parameter version of the present instance also obstructs staircase scores. This theorem records the midpoint.

For nine beads of two colors and three recipients there are nonnegative values and nonnegative fractional shares with unit columns, respective color quotas one and two per recipient, and load five for each. Every assignment to positive shares uses at most five cuts yet fails either color fairness or EF1.
-/

namespace NeckSupport
open Finset

abbrev Word := Fin 9 → Fin 3

def color : Fin 9 → Fin 2 := ![1,0,1,0,1,0,1,1,1]
def val : Fin 9 → ℕ := ![2,4,0,0,0,3,0,4,2]

/-- Each bead is cut into two half-beads for recording shares. The six
consecutive pieces have labels 0,1,0,2,1,0. Only five beads change label. -/
def firstHalf : Word := ![0,0,1,1,0,2,2,2,1]
def lastHalf : Word := ![0,1,1,0,2,2,2,1,0]

def mass (i : Fin 3) (b : Fin 9) : ℕ :=
  (if firstHalf b = i then 1 else 0) + (if lastHalf b = i then 1 else 0)

lemma columns : ∀ b, ∑ i, mass i b = 2 := by decide +kernel

lemma quotas : ∀ i c, (∑ b ∈ univ.filter (fun b => color b = c), mass i b) =
    2 * (![1,2] c : ℕ) := by decide +kernel

lemma loads : ∀ i, (∑ b, mass i b * val b) = 10 := by decide +kernel

/-- Independent choices at the five split beads in their order on the line. -/
def word (u a b c d : Bool) : Word :=
  ![0, if u then 0 else 1, 1, if a then 1 else 0, if b then 2 else 0,
    2, 2, if c then 1 else 2, if d then 0 else 1]

lemma shape (s : Word) (hs : ∀ b, 0 < mass (s b) b) :
    ∃ u a b c d, s = word u a b c d := by
  have h0 := (show ∀ i, 0 < mass i 0 → i = 0 by decide) _ (hs 0)
  obtain ⟨u,h1⟩ := (show ∀ i, 0 < mass i 1 →
    ∃ u : Bool, i = if u then 0 else 1 by decide) _ (hs 1)
  have h2 := (show ∀ i, 0 < mass i 2 → i = 1 by decide) _ (hs 2)
  obtain ⟨a,h3⟩ := (show ∀ i, 0 < mass i 3 →
    ∃ a : Bool, i = if a then 1 else 0 by decide) _ (hs 3)
  obtain ⟨b,h4⟩ := (show ∀ i, 0 < mass i 4 →
    ∃ b : Bool, i = if b then 2 else 0 by decide) _ (hs 4)
  have h5 := (show ∀ i, 0 < mass i 5 → i = 2 by decide) _ (hs 5)
  have h6 := (show ∀ i, 0 < mass i 6 → i = 2 by decide) _ (hs 6)
  obtain ⟨c,h7⟩ := (show ∀ i, 0 < mass i 7 →
    ∃ c : Bool, i = if c then 1 else 2 by decide) _ (hs 7)
  obtain ⟨d,h8⟩ := (show ∀ i, 0 < mass i 8 →
    ∃ d : Bool, i = if d then 0 else 1 by decide) _ (hs 8)
  refine ⟨u,a,b,c,d,?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

set_option maxRecDepth 5000 in
lemma budget : ∀ u a b c d, open_necklace_cuts (word u a b c d) ≤ 5 := by
  decide +kernel

def count (s : Word) (i : Fin 3) (j : Fin 2) : ℕ :=
  ((bundle_of s i).filter (fun b => color b = j)).card

set_option maxRecDepth 5000 in
/-- The quota of color 0 couples the first two choices. The quotas of
color 1 couple the other three, leaving only four possible allocations. -/
lemma choices : ∀ u a b c d,
    count (word u a b c d) 0 0 = count (word u a b c d) 2 0 →
    count (word u a b c d) 0 1 = count (word u a b c d) 1 1 →
    count (word u a b c d) 1 1 = count (word u a b c d) 2 1 →
    a = u ∧ c = b ∧ d = b := by
  decide +kernel

def low (u b : Bool) : Fin 3 := if b then 2 else if u then 1 else 0
def high (u b : Bool) : Fin 3 := if b then (if u then 0 else 1) else 2

lemma strict_envy : ∀ u b,
    (∑ x ∈ bundle_of (word u u b b b) (low u b), val x) <
        ∑ x ∈ bundle_of (word u u b b b) (high u b), val x ∧
    ∀ g ∈ bundle_of (word u u b b b) (high u b),
      (∑ x ∈ bundle_of (word u u b b b) (low u b), val x) <
        ∑ x ∈ (bundle_of (word u u b b b) (high u b)).erase g, val x := by
  decide +kernel

lemma impossible (u a b c d : Bool)
    (hf : is_fair_necklace_splitting color (word u a b c d))
    (he : is_ef1_necklace_splitting (fun x => (val x : ℝ)) (word u a b c d)) :
    False := by
  obtain ⟨ha,hc,hd⟩ := choices u a b c d (hf 0 2 0) (hf 0 1 1) (hf 1 2 1)
  subst a
  subst c
  subst d
  rcases he (low u b) (high u b) with h | ⟨g,hg,h⟩
  · exact (strict_envy u b).1.not_ge (by simp only [← Nat.cast_sum] at h; exact_mod_cast h)
  · exact ((strict_envy u b).2 g hg).not_ge (by simp only [← Nat.cast_sum] at h; exact_mod_cast h)

end NeckSupport

open NeckSupport Finset in
theorem necklace_multicolor_support_obstruction :
    ∃ color : Fin 9 → Fin 2, ∃ v : Fin 9 → ℝ, ∃ x : Fin 3 → Fin 9 → ℝ,
      (∀ b, 0 ≤ v b) ∧ (∀ i b, 0 ≤ x i b) ∧
      (∀ b, ∑ i, x i b = 1) ∧
      (∀ i c, (∑ b ∈ univ.filter (fun b => color b = c), x i b) =
        ((![1,2] c : ℕ) : ℝ)) ∧
      (∀ i, (∑ b, x i b * v b) = 5) ∧
      ∀ σ : Fin 9 → Fin 3, (∀ b, 0 < x (σ b) b) →
        open_necklace_cuts σ ≤ 5 ∧
        ¬ (is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ) := by
  refine ⟨NeckSupport.color,fun b => (val b : ℝ),fun i b => (mass i b : ℝ) / 2,
    fun b => Nat.cast_nonneg _,fun i b => div_nonneg (Nat.cast_nonneg _) (by norm_num),
    ?_,?_,?_,?_⟩
  · intro b
    rw [← sum_div, ← Nat.cast_sum, columns]
    norm_num
  · intro i c
    rw [← sum_div, ← Nat.cast_sum, quotas]
    push_cast
    ring
  · intro i
    simp only [div_mul_eq_mul_div, ← Nat.cast_mul]
    rw [← sum_div, ← Nat.cast_sum, loads]
    norm_num
  · intro σ hσ
    have h (b : Fin 9) : 0 < mass (σ b) b := by
      by_contra! e
      have z : mass (σ b) b = 0 := Nat.eq_zero_of_le_zero e
      have p := hσ b
      simp [z] at p
    obtain ⟨u,a,b,c,d,rfl⟩ := shape σ h
    exact ⟨budget u a b c d, fun e => impossible u a b c d e.1 e.2⟩
