import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeLogRowOfTimed
import AFTD.Kb.Tcs.MultislopeFlowCapacity
import AFTD.Kb.Tcs.MultislopeTimedFlow
import AFTD.Kb.Tcs.MultislopeTimedBill
import AFTD.Kb.Tcs.MultislopeExitDuration

/-!
# multislope_log_of_timed

Topic: online_algorithms   Node: 188a32213443

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

For m≥1, strictly increasing levels through m starting at zero, R>1 and any δ, a finite timed flow with additive allowance δ yields the split flow conditions with initial credit δ in place of zero.
-/

namespace SkiDebit
open Finset

noncomputable def bill {K : ℕ} (m : ℕ) (d : ℕ → ℝ)
    (w u : ℕ → ℕ → Fin K → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Ioc i m, ∑ a, w i j a * (u i j a + d j)

lemma partial_bill {K m : ℕ} {d : ℕ → ℝ} {w u : ℕ → ℕ → Fin K → ℝ}
    (hd : d 0 = 0) (hi : ∀ i j, i < j → j ≤ m → d i < d j)
    (hw : ∀ i j, i < j → j ≤ m → ∀ a, 0 ≤ w i j a ∧ 0 ≤ u i j a ∧
      u i j a ≤ d (i+1) - d i) {x : ℝ} (r : ℕ) (hr : r ≤ m) (hx : d r ≤ x) :
    let b := fun i => ∑ j ∈ Ioc i m, ∑ a : Fin K,
      w i j a * (min (u i j a) (max 0 (x - d i)) + if d i + u i j a ≤ x then d j else 0)
    (∑ i ∈ range r, bill m d w u i) = (∑ i ∈ range r, b i) ∧
    (∀ i, i < m → 0 ≤ b i) := by
  dsimp only
  constructor
  · refine sum_congr rfl fun i h => sum_congr rfl fun j hj => sum_congr rfl fun a _ => ?_
    have l := mem_range.mp h
    obtain ⟨p,q⟩ := mem_Ioc.mp hj
    have dl : d (i+1) ≤ d r := by
      rcases Nat.eq_or_lt_of_le (show i+1 ≤ r from l) with e|e
      · rw [e]
      exact (hi _ _ e hr).le
    have h' := (hw i j p q a).2.2
    have le : u i j a ≤ x - d i := by linarith
    rw [min_eq_left (le.trans (le_max_right _ _)), if_pos (by linarith)]
  · intro i _
    refine sum_nonneg fun j hj => sum_nonneg fun a _ => ?_
    obtain ⟨p,q⟩ := mem_Ioc.mp hj
    obtain ⟨h,h',_⟩ := hw i j p q a
    have dp : 0 < d j := hd ▸ hi 0 j (by omega) q
    exact mul_nonneg h (add_nonneg (le_min h' (le_max_left _ _)) (by split <;> simp [dp.le]))

end SkiDebit

theorem multislope_log_of_timed (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ)
    (hd : d 0 = 0) (hi : ∀ i j, i < j → j ≤ m → d i < d j)
    (R : ℝ) (hR : 1 < R) (δ : ℝ) (h : multislope_timed_flow m d R δ) :
    ∃ (f g : ℕ → ℕ → ℝ) (C : ℕ → ℝ),
      C 0 = δ ∧ (∀ i, i ≤ m → 0 ≤ C i) ∧
      (∀ i j, i < j → j ≤ m → 0 ≤ f i j ∧ 0 ≤ g i j) ∧
      ∀ i, i < m →
        (∑ j ∈ Finset.Ioc i m, (f i j + g i j)) =
          (if i = 0 then 1 else ∑ k ∈ Finset.range i, (f k i + g k i)) ∧
        (∑ j ∈ Finset.Ioc i m, d j * g i j) ≤ C i ∧
        multislope_exit_duration m i d R f ≤ d (i+1) - d i ∧
        C (i+1) ≤ C i - (∑ j ∈ Finset.Ioc i m, d j * g i j) +
          R * (d (i+1) - d i - multislope_exit_duration m i d R f) := by
  open Finset SkiDebit in
    obtain ⟨K,w,u,hw,hb,bud⟩ := h
    let C := fun i => R * d i + δ - ∑ k ∈ range i, bill m d w u k
    have mono (i j) (ij : i ≤ j) (jm : j ≤ m) : d i ≤ d j := by
      rcases ij.eq_or_lt with rfl|l
      · exact le_rfl
      exact (hi _ _ l jm).le
    have pos (i) (im : i ≤ m) : 0 ≤ d i := hd ▸ mono 0 i (Nat.zero_le _) im
    have cn (i) (im : i ≤ m) : 0 ≤ C i := by
      obtain ⟨e,p⟩ := partial_bill hd hi hw i im (le_refl (d i))
      unfold C
      rw [sub_nonneg,e]
      exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono im)
        (fun k hk _ => p k (mem_range.mp hk))) (bud _ (pos i im) (mono i m im le_rfl))
    have row (i) (im : i < m) (x : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d (i+1) - d i) :
        (∑ j ∈ Ioc i m, ∑ a, w i j a * (min (u i j a) x + if u i j a ≤ x then d j else 0))
          ≤ C i + R * x := by
      let y := d i + x
      have xy : d i ≤ y := le_add_of_nonneg_right hx
      obtain ⟨e,p⟩ := partial_bill hd hi hw i im.le xy
      have lo := pos i im.le
      have up : y ≤ d m := le_trans (by dsimp [y]; linarith : y ≤ d (i+1)) (mono _ _ im le_rfl)
      have h := bud y (lo.trans xy) up
      unfold multislope_timed_bill at h
      have mid := le_trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (show i+1 ≤ m from im)) (fun k hk _ => p k (mem_range.mp hk))) h
      rw [sum_range_succ, ← e] at mid
      simp only [y, add_sub_cancel_left, max_eq_right hx, add_le_add_iff_left] at mid
      unfold C
      linarith only [mid]
    have cap := multislope_flow_capacity (m:=m) (fun i j => ∑ a, w i j a)
      (fun i j l r => sum_nonneg fun a _ => (hw i j l r a).1) hb
    have rows (i) (im : i < m) :=
      multislope_log_row_of_timed d hi (pos i im.le) R (C i) (d (i+1) - d i)
        hR (cn i im.le) (sub_nonneg.mpr (hi i _ (Nat.lt_succ_self _) im).le) (w i) (u i)
        (fun j hj => hw i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2) (cap i im) (row i im)
    choose! f g good using rows
    have split (i j) (l : i < j) (r : j ≤ m) :=
      (good i (l.trans_le r)).1 j (mem_Ioc.mpr ⟨l,r⟩)
    refine ⟨f,g,C,by simp [C,hd],cn,fun i j l r => ⟨(split i j l r).1,(split i j l r).2.1⟩,?_⟩
    intro i im
    obtain ⟨_,paid,dur,le⟩ := good i im
    refine ⟨?_,paid,dur,?_⟩
    · refine Eq.trans (sum_congr rfl (fun j hj =>
        (split i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2).2.2)) ((hb i im).trans ?_)
      split
      · rfl
      exact sum_congr rfl fun k hk => (split k i (mem_range.mp hk) im.le).2.2.symm
    · change _ + R * multislope_exit_duration m i d R f ≤ bill m d w u i at le
      unfold C
      rw [sum_range_succ]
      linarith only [le]
