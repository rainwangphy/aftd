import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoFailedTrials
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_seventh_fallback_trials

Topic: fair_division   Node: cda17ae30752

Provenance: helper lemma. OP-4106, IN-2833. Extension of mms_seventh_two_failed_trials to the price of recovering one further board. First-player fallback in the shadow auction for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/fallback.md and arXiv:2612.31277 §3.

For a monotone winning family where pairs lose and seven losing sets never cover, let K be a second-player failure. Every two distinct indexed trials together with K cover all goods. Charge zero for a second-player win, l for a first-player win only, and h otherwise, with 0 ≤ l ≤ h. The total charge is at most max(h,2l), and at most h if K itself loses playing first.
-/

set_option maxHeartbeats 1400000
namespace MmsSeventhTiers
open Finset MmsSeventhOpenings
variable {α : Type} [DecidableEq α] {W : Finset α → Prop}

lemma first_of_cover (m : Monotone W)
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j)
    (small : ∀ a b : α, ¬ W {a,b}) {K U V : Finset α}
    (bad : ¬ MmsPicking.play K W false) (u : ¬ MmsPicking.play U W false)
    (v : ¬ MmsPicking.play V W false) (cov : ∀ x, x ∈ K ∨ x ∈ U ∨ x ∈ V) :
    MmsPicking.play K W true := by
  obtain ⟨z,_⟩ := (mms_seventh_two_failed_trials W m rank small K U V bad u v cov).1
  obtain ⟨b,hb⟩ := denial m z U u
  obtain ⟨c,hc⟩ := denial m z V v
  apply MmsPicking.start m
  intro S _
  by_contra! l
  have hk : hole W K b := by
    refine ⟨S,K \ S,l.1,l.2,?_⟩
    intro x hx
    by_cases a : x ∈ S
    · exact .inr (.inl a)
    exact .inr (.inr (mem_sdiff.mpr ⟨hx,a⟩))
  have f := (isolate rank small hk hb hc cov).1
  have g := (isolate rank small hb hk hc (fun x => by specialize cov x; tauto)).1
  exact f.2.1 g.1
end MmsSeventhTiers

open scoped Classical in
theorem mms_seventh_fallback_trials {α ι : Type} [DecidableEq α] [Fintype ι]
    (W : Finset α → Prop) (m : Monotone W)
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j)
    (small : ∀ a b : α, ¬ W {a,b})
    (K : Finset α) (bad : ¬ MmsPicking.play K W false)
    (U : ι → Finset α) (cov : ∀ i j, i ≠ j → ∀ x, x ∈ K ∨ x ∈ U i ∨ x ∈ U j)
    (h l : ℝ) (nn : 0 ≤ l) (le : l ≤ h) :
    (∑ i, if MmsPicking.play (U i) W false then (0 : ℝ)
      else if MmsPicking.play (U i) W true then l else h) ≤
      if MmsPicking.play K W true then max h (2*l) else h := by
  classical
  let f (i : ι) := if MmsPicking.play (U i) W false then (0 : ℝ)
      else if MmsPicking.play (U i) W true then l else h
  let H := if MmsPicking.play K W true then max h (2*l) else h
  have bh : h ≤ H := by unfold H; split <;> simp
  change (∑ i, f i) ≤ H
  by_cases allwin : ∀ i, MmsPicking.play (U i) W false
  · simpa [f,allwin] using nn.trans (le.trans bh)
  push Not at allwin
  obtain ⟨i,u⟩ := allwin
  by_cases single : ∀ j, j ≠ i → MmsPicking.play (U j) W false
  · rw [Finset.sum_eq_single i]
    · unfold f
      simp only [if_neg u]
      split
      · exact le.trans bh
      · exact bh
    · intro j _ ji
      simp [f,single j ji]
    simp
  push Not at single
  obtain ⟨j,ji,v⟩ := single
  have c := cov i j ji.symm
  have kt := MmsSeventhTiers.first_of_cover m rank small bad u v c
  have it := MmsSeventhTiers.first_of_cover m rank small u bad v
    (fun x => by specialize c x; tauto)
  have jt := MmsSeventhTiers.first_of_cover m rank small v bad u
    (fun x => by specialize c x; tauto)
  have win := (mms_seventh_two_failed_trials W m rank small K _ _ bad u v c).2
  calc
    (∑ a, f a) = ∑ a ∈ ({i,j} : Finset ι), f a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ ne
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
      have z := win (U k) (cov i k (Ne.symm ne.1)) (cov j k (Ne.symm ne.2))
      simp [f,z]
    _ = 2*l := by simp [f,u,v,it,jt,ji.symm,two_mul]
    _ ≤ H := by simp [H,kt]
