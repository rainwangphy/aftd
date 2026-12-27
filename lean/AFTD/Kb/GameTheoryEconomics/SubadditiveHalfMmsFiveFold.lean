import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsLinearBenchmark
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsLottery

/-!
# subadditive_half_mms_five_fold

Topic: fair_division   Node: d3043a9d44d0

Provenance: helper lemma. OP-4106, IN-3057. Reduction for the one-quarter campaign in state/campaigns/subadditive_one_quarter_mms.md. See arXiv:2612.31277, Lemmas 1.2 and 3.1, and subadditive_half_mms_linear_benchmark.

For n positive and any m, given n real-valued normalized monotone subadditive valuations on subsets of m goods, there is one bundle per agent worth at least half that agent’s n-way maximin share, with each good in at most five bundles.
-/

set_option maxHeartbeats 800000
namespace MmsLayers
open Finset

def Can (d r t : ℕ) : Prop :=
  ∀ {n m : ℕ}, 0 < n → r*n ≤ d → ∀ v : Fin n → Finset (Fin m) → ℝ,
    (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) →
    ∃ S : Fin n → Finset (Fin m),
      (∀ i, (1/2:ℝ) * maximin_share (v i) d ≤ v i (S i)) ∧
      ∀ e, (univ.filter fun i => e ∈ S i).card ≤ t

lemma final_round {d r : ℕ}
    (h : ∀ (n m : ℕ), 0 < n → r*n ≤ d → ∀ v : Fin n → Finset (Fin m) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
        ∀ S T, v i (S ∪ T) ≤ v i S + v i T) →
      ∃ σ : Fin m → Fin n, ∀ i, (1/2:ℝ) * maximin_share (v i) d ≤ v i (bundle_of σ i)) :
    Can d r 1 := by
  intro n m hn hd v hv
  obtain ⟨σ,hs⟩ := h n m hn hd v hv
  refine ⟨bundle_of σ,hs,fun e => card_le_one.mpr fun i hi j hj => ?_⟩
  exact (mem_filter.mp (mem_filter.mp hi).2).2.symm.trans (mem_filter.mp (mem_filter.mp hj).2).2

lemma before {d r s t : ℕ} (hd : 0 < d) (hs : s ≤ r*(r+1)) (next : Can d s t) :
    Can d r (t+1) := by
  classical
  intro n m hn hr v hv
  obtain ⟨σ,hσ⟩ := (subadditive_half_mms_lottery hn hd hr v hv).2
  let R := univ.filter fun i => v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) d
  have bound : s * R.card ≤ d := calc
    _ ≤ r*(r+1)*R.card := Nat.mul_le_mul_right _ hs
    _ ≤ r*n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hσ
    _ ≤ _ := hr
  have tail : ∃ A : Fin R.card → Finset (Fin m),
      (∀ j, (1/2:ℝ) * maximin_share (v (R.equivFin.symm j)) d ≤ v (R.equivFin.symm j) (A j)) ∧
      ∀ e, (univ.filter fun j => e ∈ A j).card ≤ t := by
    by_cases pos : 0 < R.card
    · exact next pos bound (fun j => v (R.equivFin.symm j)) (fun _ => hv _)
    refine ⟨fun _ => ∅, fun j => (pos (Nat.zero_lt_of_lt j.isLt)).elim, ?_⟩
    simp
  obtain ⟨A,hA,card⟩ := tail
  let S (i) := if hi : i ∈ R then A (R.equivFin ⟨i,hi⟩) else bundle_of σ i
  refine ⟨S,fun i => ?_,fun e => ?_⟩
  · by_cases hi : i ∈ R
    · simpa [S,hi] using hA (R.equivFin ⟨i,hi⟩)
    · rw [show S i = bundle_of σ i from dif_neg hi]
      exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  let f : Fin R.card → Fin n := fun j => (R.equivFin.symm j).val
  let V := (univ.filter fun j => e ∈ A j).image f
  have sub : (univ.filter fun i => e ∈ S i) ⊆ insert (σ e) V := by
    intro i hi
    have h := (mem_filter.mp hi).2
    by_cases ir : i ∈ R
    · refine mem_insert_of_mem (mem_image.mpr ⟨R.equivFin ⟨i,ir⟩,
        mem_filter.mpr ⟨mem_univ _,by simpa [S,ir] using h⟩,by simp [f]⟩)
    simp only [S,dif_neg ir] at h
    exact mem_insert.mpr (.inl (mem_filter.mp h).2.symm)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (card e)) 1))

end MmsLayers

theorem subadditive_half_mms_five_fold (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ S : Fin n → Finset (Fin m),
      (∀ i, (1/2:ℝ) * maximin_share (v i) n ≤ v i (S i)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ S i).card ≤ 5 := open MmsLayers in by
  have a : Can n 43 1 := final_round fun r l hr h =>
    subadditive_half_mms_linear_benchmark r l n hr (by omega)
  have b : Can n 42 2 := before hn (by decide) a
  have c : Can n 6 3 := before hn (by decide) b
  have d : Can n 2 4 := before hn (by decide) c
  exact (before (r:=1) hn (by decide) d) hn (by simp) v hv
