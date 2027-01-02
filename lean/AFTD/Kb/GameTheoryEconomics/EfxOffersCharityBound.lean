import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_offers_charity_bound

Topic: fair_division   Node: bc39225a86a2

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Interpolation from the previous charity bound to complete EFX.

Given nonnegative additive utilities, suppose EfxDepth.Start u d holds. This is a partial EFX allocation with a nonempty pool of at most n−3 unassigned goods, each agent covering the value of this pool, such that EfxOffer.Openings holds for each subpool of size at most d. Then some partial EFX allocation retains charity with at most n−3−d unassigned goods, using natural subtraction.
-/

set_option maxHeartbeats 1400000
namespace EfxDepth
open Finset EfxTwin EfxOffer
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m} {U : Bag m}

def Ready (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m) (d : ℕ) :=
  ∀ W ⊆ U, W.card ≤ d → Openings u X W

def Start (u : Fin n → Fin m → ℝ) (d : ℕ) :=
  ∃ (X : Fin n → Bag m) (U : Bag m), is_partial_allocation X ∧
    (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) ∧
    (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
    (∀ i, EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) ∧
    U.Nonempty ∧ U.card ≤ n - 3 ∧ Ready u X U d

lemma restrict (h : Openings u X U) (d : ℕ) : Ready u X U d := by
  intro W sub _ g gw T b inj hb
  refine h g (sub gw) T b inj (fun i it => ⟨?_,(hb i it).2⟩)
  exact erase_subset_erase g sub (hb i it).1

lemma singleton_iff : Ready u X U 1 ↔
    ∀ g ∈ U, ∃ j, ∀ i, i ≠ j → Pass (u i) (X i) (insert g (X j)) := by
  constructor
  · intro h g gu
    obtain ⟨j,_,ok⟩ := h {g} (singleton_subset_iff.mpr gu) (by simp) g
      (mem_singleton_self _) ∅ (fun _ => g) (by simp) (by simp)
    exact ⟨j,fun i ne => (ok i ne).resolve_right (fun w => notMem_empty _ w.1)⟩
  intro h W _sub sz g gw T b _inj hb
  obtain ⟨j,ok⟩ := h _ (_sub gw)
  refine ⟨j,fun jt => ?_,fun i ne => Or.inl (ok i ne)⟩
  have empty : W.erase g = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem gw]; omega)
  have z := (hb j jt).1
  rw [empty] at z
  exact notMem_empty _ z

end EfxDepth
open Finset EfxTwin EfxOffer EfxDepth

theorem efx_offers_charity_bound {n m d : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (start : Start u d) :
    ∃ (Y : Fin n → Bag m) (L : Bag m), is_partial_allocation Y ∧
      (∀ i j, i ≠ j → Pass (u i) (Y i) (Y j)) ∧
      (∀ i, Disjoint L (Y i)) ∧ (∀ g, g ∈ L ∨ ∃ i, g ∈ Y i) ∧
      (∀ i, EfxTwin.V (u i) L ≤ EfxTwin.V (u i) (Y i)) ∧ L.card ≤ n - 3 - d := by
  classical
  obtain ⟨X,U,dis,fair,free,full,low,_,sz,ok⟩ := start
  obtain ⟨W,sub,count⟩ := exists_subset_card_eq (s := U) (n := min d U.card)
    (min_le_right _ _)
  let D := univ.filter (EfxOffer.Fits u X W)
  have init : (fun _ => ∅) ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [EfxOffer.Fits,is_partial_allocation] using fair
  obtain ⟨B,bm,top⟩ := D.exists_max_image (fun Z => ∑ i, EfxOffer.merit u Z i) ⟨_,init⟩
  have r := (mem_filter.mp bm).2
  have cov := EfxOffer.Fits.cover hu fair (fun i => (free i).mono_left sub)
    (ok W sub (count.le.trans (min_le_left _ _))) r
    (fun C t => top C (mem_filter.mpr ⟨mem_univ _,t⟩))
  obtain ⟨db,sb,_,pass⟩ := r
  have sep (i j) : Disjoint (B i) (X j) := (free j).mono_left ((sb i).trans sub)
  refine ⟨fun i => X i ∪ B i,U \ W,?_,pass,?_,?_,?_,?_⟩
  · exact fun i j ne => disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨dis _ _ ne,(sep j i).symm⟩,disjoint_union_right.mpr ⟨sep i j,db _ _ ne⟩⟩
  · exact fun i => disjoint_union_right.mpr ⟨(free i).mono_left sdiff_subset,
      disjoint_left.mpr fun _ t b => (mem_sdiff.mp t).2 (sb _ b)⟩
  · intro g
    by_cases gw : g ∈ W
    · obtain ⟨i,gi⟩ := cov g gw
      exact .inr ⟨i,mem_union_right _ gi⟩
    rcases full g with gu|⟨i,gi⟩
    · exact .inl (mem_sdiff.mpr ⟨gu,gw⟩)
    exact .inr ⟨i,mem_union_left _ gi⟩
  · intro i
    have mono {A C : Bag m} (h : A ⊆ C) :
        EfxTwin.V (u i) A ≤ EfxTwin.V (u i) C :=
      sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hu _ _)
    exact (mono sdiff_subset).trans ((low i).trans (mono subset_union_left))
  rw [card_sdiff_of_subset sub,count]
  omega
