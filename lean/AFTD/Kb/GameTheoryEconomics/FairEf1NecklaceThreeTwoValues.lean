import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceQuestionSix
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeContinuousScores
import AFTD.Kb.GameTheoryEconomics.NecklaceTwoValuesPerColor
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceOfConvexScore
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.NecklaceHighCountsRealization

/-!
# fair_ef1_necklace_three_two_values

Topic: fair_division   Node: 9d5e232c3efb

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Conjecture 1.2 and Section 6.2, for three recipients and at most two values in each color.

On an open necklace of n ordered beads with k colors and every color count divisible by three, let v be a common nonnegative real valuation. For every color c assume there are two real numbers such that every bead of color c has one of these two values. They may coincide and may be different for different colors. There exists an assignment to three recipients with at most 2(k+1) adjacent transitions, equal counts of every color for all recipients, and EF1. For every ordered pair i,j the value of i is at least the value of j after removing at most one bead of j.
-/

set_option maxHeartbeats 800000
namespace NeckAnswers
open Finset

lemma twoOrdered {n k : ℕ}
    (color : Fin n → Fin k) (high : Fin n → Bool)
    (base d : Fin k → ℝ) (hb : ∀ c, 0 ≤ base c) (hd : ∀ c, 0 ≤ d c)
    (hc : ∀ c, 3 ∣ (univ.filter (fun b => color b = c)).card) :
    ∃ σ : Fin n → Fin 3, open_necklace_cuts σ ≤ 2*(k+1) ∧
      is_fair_necklace_splitting color σ ∧
      is_ef1_necklace_splitting (NeckLevels.layerValue color high base d) σ := by
  let A := fun c => univ.filter (fun b => color b = c)
  let q (c) := (A c).card / 3
  refine necklace_two_values_per_color (t := 3) (by decide) color high q base d hb hd ?_
  intro f cf
  let a := fun (c : Fin k) (x : Fin n → ℝ) => ∑ b ∈ A c, x b
  let F : Fin (k+1) → (Fin n → ℝ) → ℝ := Fin.cons f a
  have cont (i) : Continuous (F i) := by
    cases i using Fin.cases with
    | zero => simpa [F] using cf
    | succ c => simpa [F,a] using
        (show Continuous (fun x : Fin n → ℝ => ∑ b ∈ A c, x b) by fun_prop)
  obtain ⟨x,hx,col,eq,cut⟩ := necklace_prime_continuous_scores (p := 3) F cont
  have he (c : Fin k) (i j : Fin 3) : ∑ b ∈ A c, x i b = ∑ b ∈ A c, x j b := by
    simpa [F,a] using eq c.succ i j
  exact ⟨x,hx,col,quotas (by decide) A q (fun c => (Nat.mul_div_cancel' (hc c)).symm) x col he,
    fun _ => ⟨univ,by simp,fun i hi => (hi (mem_univ _)).elim⟩,
    by simpa [F] using eq 0,cut⟩

end NeckAnswers

open Finset in
theorem fair_ef1_necklace_three_two_values {n k : ℕ}
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hc : ∀ c, 3 ∣ (univ.filter (fun b => color b = c)).card)
    (h2 : ∀ c, ∃ a d : ℝ, ∀ b, color b = c → v b = a ∨ v b = d) :
    ∃ σ : Fin n → Fin 3, open_necklace_cuts σ ≤ 2*(k+1) ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  classical
  choose a d had using h2
  let low := fun c => max 0 (min (a c) (d c))
  let top := fun c => max 0 (max (a c) (d c))
  let gap := fun c => top c - low c
  have hg (c) : 0 ≤ gap c :=
    sub_nonneg.mpr (max_le_max le_rfl ((min_le_left _ _).trans (le_max_left _ _)))
  have alt (b) : v b = low (color b) ∨ v b = top (color b) := by
    unfold low top
    specialize had (color b) b rfl
    have := hv b
    simp only [max_def,min_def] <;> split_ifs <;> grind
  obtain ⟨e,w,hw,ew⟩ := NecklaceLayer.decompose gap hg
  let C := fun b => e.symm (color b)
  let base := fun c => low (e c)
  let high := fun b => decide (v b = top (color b))
  have hC (c) : 3 ∣ (univ.filter (fun b => C b = c)).card := by
    simpa [C,Equiv.symm_apply_eq] using hc (e c)
  obtain ⟨σ,hcut,hf,he⟩ := NeckAnswers.twoOrdered C high base w
    (fun c => le_max_left _ _) hw hC
  refine ⟨σ,hcut,?_,?_⟩
  · intro i j u
    simpa [C] using hf i j (e.symm u)
  · have eq : NeckLevels.layerValue C high base w = v := by
      funext b
      by_cases hh : v b = top (color b)
      · have e' := ew (C b)
        simp only [C,Equiv.apply_symm_apply] at e'
        simp [NeckLevels.layerValue,C,high,base,hh,← e',gap]
      · simp [NeckLevels.layerValue,C,high,base,hh]
        exact ((alt b).resolve_right hh).symm
    rwa [eq] at he
