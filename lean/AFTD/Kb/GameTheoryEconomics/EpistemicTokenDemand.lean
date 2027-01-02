import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicTransferPayments
import AFTD.Kb.GameTheoryEconomics.EpistemicIsolatedItems
import AFTD.Kb.GameTheoryEconomics.EpistemicTwoTransfers
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_token_demand

Topic: fair_division   Node: 4e4f9816ddbf

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For k≥1, in any allocation preserving or enlarging the first agent's Q in the two-valuation construction, some other agent fails the forward epistemic EFX test.
-/

namespace EpistemicLock
open Finset
set_option maxHeartbeats 1200000
variable {k : ℕ}

lemma few (hk : 0 < k) {S : Bag (3*k+2)}
    (out : Disjoint S (Q k)) (i : Kid k) :
    (∑ x ∈ S, wt i x) ≤ (S ∩ T k).card * token i + k * left i := by
  have sub : S ⊆ (S ∩ T k) ∪ L k := by
    intro x hx
    have no : x ∉ Q k := disjoint_left.mp out hx
    rw [inQ] at no
    rw [mem_union,mem_inter,inT,inL]
    exact or_iff_not_imp_right.mpr (fun h => ⟨hx,by omega,by omega⟩)
  have le := sum_le_sum_of_subset_of_nonneg (f:=wt i) sub (fun g _ _ => Nat.zero_le _)
  have sep : Disjoint (S ∩ T k) (L k) := by
    apply disjoint_left.mpr
    intro x h t
    exact ((inT x).mp (mem_inter.mp h).2).2.not_ge ((inL x).mp t)
  have a : ∑ x ∈ S ∩ T k, wt i x = (S ∩ T k).card * token i := by
    rw [sum_congr rfl (fun x h => twt i (mem_inter.mp h).2),sum_const,smul_eq_mul]
  have b : ∑ x ∈ L k, wt i x = k * left i := by
    rw [sum_congr rfl (fun x h => lwt i h),sum_const,smul_eq_mul,sizeL hk]
  rwa [sum_union sep,a,b] at le

lemma demand (hk : 0 < k) {S : Bag (3*k+2)}
    (out : Disjoint S (Q k)) {i : Kid k}
    (f : is_alpha_eefx_bundle (v (wt i)) (k+2) 1 S) :
    (S ∩ T k).Nonempty ∧ (i = first k → 2 ≤ (S ∩ T k).card) := by
  have upper := few hk out i
  have spareQ : ∃ g, g ∈ Q k := card_pos.mp ((sizeQ _).symm ▸ Nat.succ_pos k)
  have heavy : i.val < 2 → 2 ≤ (S ∩ T k).card := by
    intro h
    by_contra! small
    have ne : ¬ T k ⊆ S := by
      intro sub
      rw [inter_eq_right.mpr sub,sizeT hk] at small
      omega
    obtain ⟨x,tx,xs⟩ := not_subset.mp ne
    have bad (g) (hg : g ∈ Q k) : v (wt i) S < wt i g := by
      have a := upper.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (token i)
        (show (S ∩ T k).card ≤ 1 by omega)) (k*left i))
      unfold v
      rw [show wt i g = main i from if_pos hg]
      apply Nat.cast_lt.mpr
      simp only [main,token,left,h,if_true] at a ⊢
      nlinarith
    have z := epistemic_isolated_items S (Q k) f out (by rw [sizeQ];omega) bad x xs
    exact (not_lt.mpr ((inT x).mp tx).1) ((inQ _).mp z)
  refine ⟨?_,fun eq => heavy (eq ▸ (show (first k).val < 2 by simp [first]))⟩
  by_cases h : i.val < 2
  · exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (heavy h))
  by_contra empty
  have e := not_nonempty_iff_eq_empty.mp empty
  rw [e,card_empty,zero_mul,zero_add] at upper
  have dt : Disjoint S (T k) := disjoint_iff_inter_eq_empty.mpr e
  have bad (g) (hg : g ∈ T k) : v (wt i) S < wt i g := by
    unfold v
    rw [twt i hg]
    apply Nat.cast_lt.mpr
    simp [left,token,h] at upper ⊢
    nlinarith
  obtain ⟨x,hx⟩ := spareQ
  have z := epistemic_isolated_items S (T k) f dt (by rw [sizeT hk];omega)
    bad x (fun u => disjoint_left.mp out u hx)
  exact (not_lt.mpr ((inT x).mp z).1) ((inQ _).mp hx)

end EpistemicLock
open EpistemicLock Finset

theorem epistemic_token_demand {k : ℕ} (hk : 0 < k)
    (σ : Good k → Kid k) (keep : Q k ⊆ bundle_of σ (target k)) :
    ∃ i, i ≠ target k ∧ ¬ is_alpha_eefx_bundle (v (wt i)) (k+2) 1 (bundle_of σ i) := by
  by_contra! all
  have dd (i) (ne : i ≠ target k) : Disjoint (bundle_of σ i) (Q k) := by
    apply disjoint_left.mpr
    intro x hx q
    exact ne (((mem_filter.mp hx).2).symm.trans (mem_filter.mp (keep q)).2)
  have big (i) (ne : i ≠ target k) := demand hk (dd i ne) (all i ne)
  have sub : (univ.erase (target k)) ⊆ (T k).image σ := by
    intro j hj
    obtain ⟨x,hx⟩ := (big j (mem_erase.mp hj).1).1
    obtain ⟨w,t⟩ := mem_inter.mp hx
    exact mem_image.mpr ⟨x,t,(mem_filter.mp w).2⟩
  have c := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at c
  have inj : Set.InjOn σ (T k) :=
    injOn_of_card_image_eq (le_antisymm card_image_le (by rw [sizeT hk];omega))
  have ne : first k ≠ target k := by simp [first,target]
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp ((big (first k) ne).2 rfl)
  apply xy
  exact inj (mem_inter.mp hx).2 (mem_inter.mp hy).2
    (((mem_filter.mp (mem_inter.mp hx).1).2).trans ((mem_filter.mp (mem_inter.mp hy).1).2).symm)
