import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFavoriteRelease
import AFTD.Kb.GameTheoryEconomics.EfxFavoriteRepresentatives
import AFTD.Kb.GameTheoryEconomics.EfxFavoriteShortMarket
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxOfBundleCardLeOne
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_one_favorite_exists

Topic: fair_division   Node: 6aab14ce1e0c

Provenance: original. Related work: OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

Let n,m be natural numbers with n positive, and let C be any subset of n agents. Suppose m is at most 2n plus the size of C. Give all n agents nonnegative additive real values on the m goods. Suppose that for each agent i, two distinct goods x and y, and any two-element subset P of the goods, the smaller of the values of x and y to i is at most the value of P to i. Assume also that each agent in C values every single good at most as much as any pair of distinct goods. Then there exists a complete allocation for which every agent values her own bundle at least as much as any other agent’s bundle after deleting any one good, including a zero-valued good.
-/

set_option maxHeartbeats 1400000
namespace EfxFavorite
open Finset EfxTwin

lemma chooseFav {n m : ℕ} (u : Fin n → Fin m → ℝ) (pos : 0 < m)
    (special : ∀ i x y, x ≠ y → ∀ P : Finset (Fin m), P.card = 2 →
      min (u i x) (u i y) ≤ additive_valuation (u i) P) :
    ∃ f, (∀ i x, u i x ≤ u i (f i)) ∧ Small u f := by
  have ne : (univ : Bag m).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  choose f _ best using fun i => univ.exists_max_image (u i) ne
  refine ⟨f,fun i x => best i x (mem_univ x),?_⟩
  intro i x diff P sz
  simpa only [min_eq_left (best i x (mem_univ x))] using special i x _ diff P sz

lemma representatives {n m : ℕ} (f : Fin n → Fin m) (A : Finset (Fin n)) :
    ∃ D : Finset (Fin n), D ⊆ A ∧ Set.InjOn f ↑D ∧ ∀ i ∈ A, f i ∈ D.image f := by
  classical
  let S := A.powerset.filter (fun D => ∀ i ∈ A, f i ∈ D.image f)
  have h : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun _ t => mem_image_of_mem f t⟩
  obtain ⟨D,dm,top⟩ := S.exists_min_image card ⟨_,h⟩
  have cover := (mem_filter.mp dm).2
  have ad := mem_powerset.mp (mem_filter.mp dm).1
  refine ⟨D,ad,?_,cover⟩
  intro i hi j hj eq
  change i ∈ D at hi
  change j ∈ D at hj
  by_contra ne
  have better : D.erase i ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ad),?_⟩
    intro a ha
    obtain ⟨k,kd,ek⟩ := mem_image.mp (cover a ha)
    by_cases e : k = i
    · subst k
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨Ne.symm ne,hj⟩,eq.symm.trans ek⟩
    exact mem_image.mpr ⟨k,mem_erase.mpr ⟨e,kd⟩,ek⟩
  exact (card_erase_lt_of_mem hi).not_ge (top _ better)

lemma build {n m b : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → Fin m)
    (C D : Finset (Fin n)) (hu : ∀ i g, 0 ≤ u i g) (best : ∀ i x, u i x ≤ u i (f i))
    (pair : Small u f) (inj : Set.InjOn f ↑D) (cov : ∀ i ∉ C, f i ∈ D.image f)
    (sep : Disjoint D C) (soft : ∀ i ∈ C, Light u i)
    (bs : b ≤ 1) (lo : 2*n ≤ m + D.card) (hi : m ≤ 2*n+C.card+b)
    (up : b=1 → m = 2*n+C.card+1) :
    Plan u f univ univ (univ \ D.image f) b C.card := by
  classical
  let B := univ \ (D ∪ C)
  let R := univ \ D.image f
  have total : B.card + D.card + C.card = n := by
    unfold B
    rw [add_assoc,← card_union_of_disjoint sep,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (by simpa using card_le_univ (D ∪ C))
  have stock : R.card + D.card = m := by
    have count := card_image_of_injOn inj
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,count]
    exact Nat.sub_add_cancel (by simpa [count] using card_le_univ (D.image f))
  have reg (i) (x) (xr : x ∈ R) : Safe u f i x := by
    by_cases h : i ∈ C
    · exact .inr (soft i h)
    exact .inl (fun e => (mem_sdiff.mp xr).2 (e.symm ▸ cov i h))
  have off : Disjoint B (D ∪ C) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have p := efx_favorite_release u f B C D R b hu best pair off sep inj
    (fun _ _ j jc => .inr (soft j jc))
    (fun i id h => (mem_sdiff.mp h).2 (mem_image_of_mem f id))
    reg (fun _ i ib => cov i fun t => (mem_sdiff.mp ib).2 (mem_union_right _ t))
    bs (by omega) (by omega) (fun be => by have := up be;omega)
  have allB : B ∪ (D ∪ C) = univ := by ext x;simp only [B,mem_union,mem_sdiff,mem_univ];tauto
  have allR : D.image f ∪ R = univ := by ext x;simp only [R,mem_union,mem_sdiff,mem_univ];tauto
  rwa [allB,allR] at p

end EfxFavorite

open Finset EfxTwin EfxFavorite

theorem efx_one_favorite_exists {n m : ℕ} (hn : 0 < n) (C : Finset (Fin n)) (hm : m ≤ 2*n+C.card)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (special : ∀ i x y, x ≠ y → ∀ P : Finset (Fin m), P.card = 2 →
      min (u i x) (u i y) ≤ additive_valuation (u i) P)
    (soft : ∀ i ∈ C, ∀ x, ∀ P : Finset (Fin m), P.card = 2 →
      u i x ≤ additive_valuation (u i) P) :
    ∃ σ : Fin m → Fin n, is_efx_goods u σ := by
  classical
  by_cases small : m ≤ n
  · exact ⟨Fin.castLE small,efx_of_bundle_card_le_one u hu _ (fun _ _ h => Fin.ext (congrArg (fun a : Fin n => a.val) h))⟩
  obtain ⟨f,best,pair⟩ := EfxFavorite.chooseFav u (by omega) special
  let A : Finset (Fin n) := if m ≤ 2*n then ∅ else C
  have sub : A ⊆ C := by unfold A;split <;> simp
  have enough : m ≤ 2*n+A.card := by unfold A;split <;> omega
  obtain ⟨D,da,inj,hcov⟩ := EfxFavorite.representatives f (univ \ A)
  have sep : Disjoint D A := disjoint_left.mpr fun _ h => (mem_sdiff.mp (da h)).2
  have cov (i) (h : i ∉ A) := hcov i (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  by_cases bound : m+D.card ≤ 2*n
  · have emp : A = ∅ := if_pos (by omega)
    exact efx_favorite_short_market u f D hu best pair inj
      (fun i => cov i (by simp [emp])) (by omega) bound
  obtain ⟨X,U,_,d,_,a,full,last⟩ := EfxFavorite.build (b:=0) u f A D hu best pair inj
    cov sep (fun i h => soft i (sub h)) (by omega) (by omega) (by omega) (by omega)
  rcases last with ⟨_,rfl⟩|⟨bad,_⟩|⟨bad,_⟩
  · obtain ⟨σ,h,_⟩ := efx_spare_offers u hu X ∅
      (fun i j ne => (d i (mem_univ i) j (mem_univ j) ne).1)
      (fun i j ne => (d i (mem_univ i) j (mem_univ j) ne).2)
      (fun i => (a i (mem_univ i)).1) (fun g => by simpa using full g (mem_univ g))
      (fun _ h => (notMem_empty _ h).elim)
    exact ⟨σ,h⟩
  · contradiction
  · contradiction
