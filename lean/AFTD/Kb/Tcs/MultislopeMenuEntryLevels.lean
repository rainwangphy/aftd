import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeLogGridSchedule
import AFTD.Kb.Tcs.MultislopeOfflineCost
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# multislope_menu_entry_levels

Topic: online_algorithms   Node: 6c1b3b651f85

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

For any menu with n≥1 upgrades, there are k between 1 and n and levels d strictly increasing from zero through k. For every i≤k there is an option priced at most d(i) whose cost line at every T≥0 is at most max(offline cost, d(i)) whenever i=k or the offline cost is below d(i+1).
-/

namespace SkiBridge
open Finset SkiClock Filter Topology

variable {n : ℕ} {b l : ℕ → ℝ}

noncomputable def mark (b l : ℕ → ℝ) (j : ℕ) := max (b j) (entry b l j)

lemma marks (hn : 1 ≤ n) (hm : multislope_menu n b l) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ d : ℕ → ℝ, d 0 = 0 ∧
      (∀ i j, i < j → j ≤ k → d i < d j) ∧
      ∀ j, j ≤ n → ∃ a, a ≤ k ∧ mark b l j = d a := by
  let D := (range (n+1)).image (mark b l)
  have hzero : mark b l 0 = 0 := by
    simp [mark, entry, hm.1]
  have hz : 0 ∈ D := mem_image.mpr ⟨0, by simp, hzero⟩
  have hpos : 0 < mark b l 1 := lt_of_lt_of_le
    (hm.1.symm.trans_lt (hm.2.2.2 0 1 Nat.zero_lt_one hn).1) (le_max_left _ _)
  have hbig : 1 < D.card := one_lt_card.mpr ⟨0,hz,mark b l 1,
    mem_image_of_mem _ (mem_range.mpr (by omega)), hpos.ne⟩
  have hsmall : D.card ≤ n+1 := card_image_le.trans (card_range _).le
  let k := D.card - 1
  have he : D.card = k + 1 := by omega
  let d := fun i : ℕ => if hi : i ≤ k then D.orderEmbOfFin he ⟨i, by omega⟩ else 0
  have hd : ∀ i j, i < j → j ≤ k → d i < d j := by
    intro i j hij hj
    simp only [d, dif_pos hj, dif_pos (hij.le.trans hj)]
    exact (D.orderEmbOfFin he).strictMono (show (⟨i,by omega⟩ : Fin (k+1)) < ⟨j,by omega⟩ from hij)
  have ha : ∀ j, j ≤ n → ∃ a, a ≤ k ∧ mark b l j = d a := by
    intro j hj
    have hmem : mark b l j ∈ Set.range (D.orderEmbOfFin he) := by
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem _ (mem_range.mpr (by omega))
    obtain ⟨a, h⟩ := hmem
    refine ⟨a.val, by omega, ?_⟩
    simpa [d, show a.val ≤ k by omega] using h.symm
  have h0 : 0 ≤ d 0 := by
    have hm0 : d 0 ∈ D := by
      simp only [d, dif_pos (Nat.zero_le k)]
      exact orderEmbOfFin_mem _ _ _
    obtain ⟨i, hi, h⟩ := mem_image.mp hm0
    rw [← h]
    exact (price hm (Nat.le_of_lt_succ (mem_range.mp hi))).trans (le_max_left _ _)
  obtain ⟨a, ha', h⟩ := ha 0 (Nat.zero_le _)
  refine ⟨k, by omega, by omega, d, le_antisymm ?_ h0, hd, ha⟩
  rw [← hzero, h]
  rcases (Nat.zero_le a).eq_or_lt with e | e
  · exact (congrArg d e).le
  · exact (hd _ _ e ha').le

-- A target occurring arbitrarily far along the filter covers every earlier stopping level.
lemma select (hm : multislope_menu n b l) (F : Filter ℝ) [F.NeBot] {z : ℝ}
    (hpos : ∀ᶠ y in F, 0 < y)
    (hmark : ∀ᶠ y in F, ∀ j, j ≤ n → mark b l j ≤ y → mark b l j ≤ z) :
    ∃ j, j ≤ n ∧ b j ≤ z ∧ ∀ T, 0 ≤ T →
      (∀ᶠ y in F, multislope_offline_cost n b l T ≤ y) →
        b j + l j * T ≤ max (multislope_offline_cost n b l T) z := by
  have hp : ∃ᶠ y in F, ∃ j ∈ range (n+1), b j ≤ z ∧ ∀ T, 0 ≤ T →
      multislope_offline_cost n b l T ≤ y →
      b j + l j * T ≤ max (multislope_offline_cost n b l T) z := by
    apply Eventually.frequently
    filter_upwards [hpos, hmark] with y hy h
    obtain ⟨j, hj, hb, he, hh⟩ := cover hm hy
    have hz := h j hj (max_le hb he)
    exact ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), (le_max_left _ _).trans hz,
      fun T hT ht => (hh T hT ht).trans (max_le_max le_rfl ((le_max_right _ _).trans hz))⟩
  rw [frequently_exists_finset] at hp
  obtain ⟨j, hj, h⟩ := hp
  refine ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), h.exists.choose_spec.1, ?_⟩
  intro T hT ht
  obtain ⟨y, ⟨_, hy⟩, hty⟩ := (h.and_eventually ht).exists
  exact hy T hT hty

theorem levels (hn : 1 ≤ n) (hm : multislope_menu n b l) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ d : ℕ → ℝ, d 0 = 0 ∧
      (∀ i j, i < j → j ≤ k → d i < d j) ∧
      ∀ i, i ≤ k → ∃ j, j ≤ n ∧ b j ≤ d i ∧ ∀ T, 0 ≤ T →
        (i = k ∨ multislope_offline_cost n b l T < d (i+1)) →
        b j + l j * T ≤ max (multislope_offline_cost n b l T) (d i) := by
  obtain ⟨k, hk, hkn, d, hd0, hd, ha⟩ := marks hn hm
  refine ⟨k, hk, hkn, d, hd0, hd, ?_⟩
  intro i hi
  have hm' : ∀ a, a ≤ i → d a ≤ d i := by
    intro a ha'
    rcases ha'.eq_or_lt with e|e
    · exact (congrArg d e).le
    · exact (hd _ _ e hi).le
  rcases hi.eq_or_lt with e | e
  · subst i
    obtain ⟨j,hj,hb,hh⟩ := select hm atTop (z := d k) (eventually_gt_atTop 0)
      (Eventually.of_forall (by
        intro y j hj _
        obtain ⟨a, ha', he⟩ := ha j hj
        exact he.trans_le (hm' _ ha')))
    exact ⟨j,hj,hb,fun T hT _ => hh T hT (eventually_ge_atTop _)⟩
  · have hpos := hd0.symm.trans_lt (hd 0 (i+1) (by omega) e)
    obtain ⟨j,hj,hb,hh⟩ := select hm (𝓝[<] (d (i+1))) (z := d i)
      ((eventually_gt_nhds hpos).filter_mono nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        intro j hj h
        obtain ⟨a,ha',he⟩ := ha j hj
        refine he.trans_le (hm' a ?_)
        change y < d (i+1) at hy
        rw [he] at h
        by_contra! hia
        rcases (show i+1 ≤ a by omega).eq_or_lt with h'|h'
        · rw [h'] at hy
          exact hy.not_ge h
        · exact hy.not_ge ((hd _ _ h' ha').le.trans h))
    exact ⟨j,hj,hb,fun T hT ht => hh T hT
      (((eventually_gt_nhds (ht.resolve_left e.ne)).filter_mono nhdsWithin_le_nhds).mono
        fun _ h' => h'.le)⟩

end SkiBridge

theorem multislope_menu_entry_levels {n : ℕ} (hn : 1 ≤ n) {b l : ℕ → ℝ}
    (hm : multislope_menu n b l) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ d : ℕ → ℝ, d 0 = 0 ∧
      (∀ i j, i < j → j ≤ k → d i < d j) ∧
      ∀ i, i ≤ k → ∃ j, j ≤ n ∧ b j ≤ d i ∧ ∀ T, 0 ≤ T →
        (i = k ∨ multislope_offline_cost n b l T < d (i+1)) →
        b j + l j * T ≤ max (multislope_offline_cost n b l T) (d i) := by
  exact SkiBridge.levels hn hm
