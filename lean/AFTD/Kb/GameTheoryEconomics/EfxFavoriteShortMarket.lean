import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_favorite_short_market

Topic: fair_division   Node: 6bd9d67a5f1f

Provenance: helper lemma. OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

Given a favorite good in each nonnegative row with every other singleton covered by every pair, let D contain exactly one representative for each distinct favorite. With at least n and at most 2n minus the number of representatives goods there is a complete EFX allocation.
-/

set_option maxHeartbeats 1400000
set_option maxHeartbeats 1400000
namespace EfxFewFav
open Finset EfxTwin
variable {n m : ℕ}

lemma shortPass (v : Fin m → ℝ) (nn : ∀ g, 0 ≤ v g) (A B : Bag m)
    (sz : B.card ≤ 2)
    (pay : B.card = 2 → ∀ g ∈ B, v g ≤ EfxTwin.V v A) :
    Pass v A B := by
  intro x hx
  have count := card_erase_add_one hx
  by_cases e : B.erase x = ∅
  · unfold EfxTwin.V additive_valuation
    rw [e, sum_empty]
    exact sum_nonneg fun g _ => nn g
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  obtain ⟨g, eg⟩ := card_eq_one.mp (show (B.erase x).card = 1 by omega)
  have gb : g ∈ B := mem_of_mem_erase (show g ∈ B.erase x by rw [eg]; exact mem_singleton_self _)
  simpa only [eg, EfxTwin.V, additive_valuation, sum_singleton] using pay (by omega) g gb

/-- Take a best singleton while the remaining agents have room for the rest.
When the capacity is tight, every agent will hold a pair. -/
lemma takeRegular (v : Fin m → ℝ) (R : Bag m) (r : ℕ)
    (ok : ∀ g ∈ R, ∀ P : Bag m, P.card = 2 → v g ≤ EfxTwin.V v P)
    (lo : r + 1 ≤ R.card) (hi : R.card ≤ 2 * (r + 1)) :
    ∃ T ⊆ R, T.card ≤ 2 ∧ (T.card = 2 ↔ R.card = 2 * (r + 1)) ∧
      r ≤ (R \ T).card ∧ (R \ T).card ≤ 2 * r ∧
      ∀ g ∈ R, v g ≤ EfxTwin.V v T := by
  by_cases e : R.card = 2 * (r + 1)
  · obtain ⟨T, sub, sz⟩ := exists_subset_card_eq (show 2 ≤ R.card by omega)
    have count := card_sdiff_of_subset sub
    exact ⟨T, sub, sz.le, iff_of_true sz e, by omega, by omega, fun g hg => ok g hg T sz⟩
  obtain ⟨g, hg, top⟩ := R.exists_max_image v (card_pos.mp (by omega))
  have sub := singleton_subset_iff.mpr hg
  have count := card_sdiff_of_subset sub
  rw [card_singleton] at count
  refine ⟨{g}, sub, by simp, by simp [e], by omega, by omega, ?_⟩
  simpa only [EfxTwin.V, additive_valuation, sum_singleton] using top

lemma regular (u : Fin n → Fin m → ℝ) (nn : ∀ i g, 0 ≤ u i g)
    (I : Finset (Fin n)) (R : Bag m)
    (ok : ∀ i, ∀ g ∈ R, ∀ P : Bag m, P.card = 2 → u i g ≤ EfxTwin.V (u i) P)
    (lo : I.card ≤ R.card) (hi : R.card ≤ 2 * I.card) :
    ∃ X : Fin n → Bag m, is_partial_allocation X ∧
      (∀ i, X i ⊆ R) ∧ (∀ g ∈ R, ∃ i ∈ I, g ∈ X i) ∧
      (∀ i, (X i).card ≤ 2) ∧ (R.card = 2 * I.card → ∀ i ∈ I, (X i).card = 2) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Pass (u i) (X i) (X j) := by
  classical
  induction I using Finset.induction_on generalizing R with
  | empty =>
    have e : R = ∅ := card_eq_zero.mp (by simpa using hi)
    exact ⟨fun _ => ∅, by simp [is_partial_allocation, e]⟩
  | @insert i I ni ih =>
    rw [card_insert_of_notMem ni] at lo hi ⊢
    obtain ⟨T, sub, ts, two, l, h, paid⟩ := takeRegular (u i) R I.card (ok i) lo hi
    obtain ⟨Y, sep, incl, cover, sz, pairs, fair⟩ := ih (R \ T)
      (fun j g hg => ok j g (mem_sdiff.mp hg).1) l h
    let X := fun j => if j = i then T else Y j
    have xi : X i = T := if_pos rfl
    have rest (j) (no : j ≠ i) : X j = Y j := if_neg no
    have old (j) (hj : j ∈ I) : X j = Y j := rest j (fun e => ni (e ▸ hj))
    have inside (j) : Y j ⊆ R := (incl j).trans sdiff_subset
    have apart (j) : Disjoint T (Y j) :=
      disjoint_left.mpr fun _ ht hy => (mem_sdiff.mp (incl j hy)).2 ht
    have tight (e : R.card = 2 * (I.card + 1)) : (R \ T).card = 2 * I.card := by
      rw [card_sdiff_of_subset sub, two.mpr e]
      omega
    refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k ne
      by_cases a : j = i
      · subst j
        rw [xi, rest k ne.symm]
        exact apart k
      rw [rest j a]
      by_cases b : k = i
      · subst k
        rw [xi]
        exact (apart j).symm
      rw [rest k b]
      exact sep j k ne
    · intro j
      by_cases e : j = i
      · rwa [e, xi]
      rw [rest j e]
      exact inside j
    · intro g hg
      by_cases a : g ∈ T
      · exact ⟨i, mem_insert_self _ _, by rwa [xi]⟩
      obtain ⟨j, hj, gj⟩ := cover g (mem_sdiff.mpr ⟨hg, a⟩)
      exact ⟨j, mem_insert_of_mem hj, by rwa [old j hj]⟩
    · intro j
      by_cases e : j = i
      · rwa [e, xi]
      rw [rest j e]
      exact sz j
    · intro e j hj
      rcases mem_insert.mp hj with rfl | h'
      · rw [xi]
        exact two.mpr e
      rw [old j h']
      exact pairs (tight e) j h'
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl | hj'
    · have h' := (mem_insert.mp hk).resolve_left ne.symm
      rw [xi, old k h']
      exact shortPass _ (nn _) _ _ (sz k) (fun _ g hg => paid g (inside k hg))
    rw [old j hj']
    rcases mem_insert.mp hk with rfl | hk'
    · rw [xi]
      exact shortPass _ (nn j) _ _ ts (fun c g hg =>
        ok j g (sub hg) _ (pairs (tight (two.mp c)) j hj'))
    rw [old k hk']
    exact fair j hj' k hk' ne

end EfxFewFav
open Finset EfxTwin EfxFewFav

theorem efx_favorite_short_market {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (f : Fin n → Fin m) (D : Finset (Fin n))
    (hu : ∀ i g, 0 ≤ u i g) (best : ∀ i x, u i x ≤ u i (f i))
    (pair : ∀ i x, x ≠ f i → ∀ P : Bag m, P.card = 2 → u i x ≤ EfxTwin.V (u i) P)
    (inj : Set.InjOn f ↑D) (rep : ∀ i, f i ∈ D.image f)
    (lo : n ≤ m) (hi : m + D.card ≤ 2*n) :
    ∃ σ : Fin m → Fin n, is_efx_goods u σ := by
  classical
  let I := univ \ D
  let R := univ \ D.image f
  have ci : I.card = n - D.card := by
    rw [show I = univ \ D from rfl, card_sdiff_of_subset (subset_univ D),
      card_univ, Fintype.card_fin]
  have cr : R.card = m - D.card := by
    rw [show R = univ \ D.image f from rfl, card_sdiff_of_subset (subset_univ _),
      card_image_of_injOn inj, card_univ, Fintype.card_fin]
  have exclude (i) (g) (hg : g ∈ R) : g ≠ f i := by
    intro e
    exact (mem_sdiff.mp hg).2 (e.symm ▸ rep i)
  obtain ⟨Y, sep, sub, cover, sz, _, fair⟩ := regular u hu I R
    (fun i g hg => pair i g (exclude i g hg)) (by omega) (by omega)
  let X := fun i => if i ∈ D then ({f i} : Bag m) else Y i
  have spec (i) (h : i ∈ D) : X i = {f i} := if_pos h
  have rest (i) (h : i ∉ D) : X i = Y i := if_neg h
  have apart (i j) : Disjoint ({f i} : Bag m) (Y j) :=
    disjoint_singleton_left.mpr fun h => exclude i _ (sub j h) rfl
  have dis : is_partial_allocation X := by
    intro i j ne
    by_cases a : i ∈ D
    · rw [spec i a]
      by_cases b : j ∈ D
      · rw [spec j b]
        exact disjoint_singleton_left.mpr fun h => ne (inj a b (mem_singleton.mp h))
      rw [rest j b]
      exact apart i j
    rw [rest i a]
    by_cases b : j ∈ D
    · rw [spec j b]
      exact (apart j i).symm
    rw [rest j b]
    exact sep i j ne
  have all (g) : ∃ i, g ∈ X i := by
    by_cases hg : g ∈ D.image f
    · obtain ⟨i, hi', rfl⟩ := mem_image.mp hg
      exact ⟨i, by rw [spec i hi']; exact mem_singleton_self _⟩
    obtain ⟨j, hj, gj⟩ := cover g (mem_sdiff.mpr ⟨mem_univ _, hg⟩)
    exact ⟨j, by rwa [rest j (mem_sdiff.mp hj).2]⟩
  have ok (i j) (ne : i ≠ j) : Pass (u i) (X i) (X j) := by
    by_cases b : j ∈ D
    · rw [spec j b]
      exact shortPass _ (hu i) _ _ (by simp) (by simp)
    rw [rest j b]
    by_cases a : i ∈ D
    · rw [spec i a]
      refine shortPass _ (hu i) _ _ (sz j) (fun _ x _ => ?_)
      simpa only [EfxTwin.V, additive_valuation, sum_singleton] using best i x
    rw [rest i a]
    exact fair i (mem_sdiff.mpr ⟨mem_univ _, a⟩) j (mem_sdiff.mpr ⟨mem_univ _, b⟩) ne
  obtain ⟨σ, efx, _⟩ := efx_spare_offers u hu X ∅ dis ok (by simp)
    (fun g => Or.inr (all g)) (by intro g h; exact (notMem_empty _ h).elim)
  exact ⟨σ, efx⟩
