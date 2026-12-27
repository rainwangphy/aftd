import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceWeightedSingletonRow
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSingletonRow
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceReserveOptions
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_three_singleton_witness

Topic: fair_division   Node: bd338aeace86

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277 Lemma 3.1 and Appendix A for unconditional guarantees. This strictly extends half_bundle_lottery_three_one_simple to arbitrary nonnegative entitlements. Its proof replaces the common two-option estimate by integration over all background price levels.

For any natural number m of goods and three agents numbered 0,1,2, let b,d be nonnegative real numbers with b+d ≤ 1. Suppose all valuations v are monotone under inclusion and subadditive on unions, and v(i,∅) ≥ 0 for every agent. Each agent has a prescribed probability distribution p(i,·) in Lottery ℝ on all bundles. For every good, assume the total probability of bundles containing it under the distribution of agent 0 is at most 1−(b+d), under agent 1 at most b, and under agent 2 at most d. For every nonempty bundle S with positive p(0,S), there is some good e in S with v(0,S) ≤ 2 v(0,{e}). Then half_bundle_lottery v p (6/7) holds, preserving all three request distributions and attaining half value with conditional probability at least 6/7 for every supported request.
-/

open Finset HalfMenus

set_option maxHeartbeats 2000000 in
theorem half_bundle_lottery_three_singleton_witness
    {m : ℕ} (b d : ℝ) (v p : Fin 3 → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (h0 : ∀ e, (∑ S, if e ∈ S then p 0 S else 0) ≤ 1-(b+d))
    (h1 : ∀ e, (∑ S, if e ∈ S then p 1 S else 0) ≤ b)
    (h2 : ∀ e, (∑ S, if e ∈ S then p 2 S else 0) ≤ d)
    (hs : ∀ S, 0 < p 0 S → S ≠ ∅ → ∃ e ∈ S, v 0 S ≤ 2*v 0 {e}) :
    half_bundle_lottery v p (6/7) := by
  classical
  refine HalfMenus.access v p (fun i => (hv i).1) hp (6/7) (by norm_num) (by norm_num) ?_
  intro w
  let F (i : Fin 3) := gain (v i) (w i)
  let G (i : Fin 3) := uplift (v i) (p i) (w i)
  have hu : HalfBarrier.menu (p 1) (G 1) (F 1) b := ⟨hb,hp 1,h1,by simp [F,gain],
    uplift_cover (hv 1).1 (hv 1).2 _ _⟩
  have ht : HalfBarrier.menu (p 2) (G 2) (F 2) d := ⟨hd,hp 2,h2,by simp [F,gain],
    uplift_cover (hv 2).1 (hv 2).2 _ _⟩
  obtain ⟨x,hx,hrow,hcol,hrev⟩ := HalfReserve.atomize (hv 0).1 (hp 0) hs (w 0)
  let D := univ.filter fun X : Fin 3 → Bundle m =>
    ∀ i k, i ≠ k → Disjoint (X i) (X k)
  have hD : D.Nonempty := ⟨fun _ => ∅,by simp [D]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image D (fun X => ∑ i, F i (X i)) hD
  let W := ∑ i, F i (X i)
  have hcap (A B C) (hab : Disjoint A B) (hca : Disjoint C A) (hcb : Disjoint C B) :
      F 1 A + F 2 B + F 0 C ≤ W := by
    have hd' : ![C,A,B] ∈ D := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact hab | exact hab.symm | exact hca | exact hca.symm |
          exact hcb | exact hcb.symm | exact (hij rfl).elim
    have hz := hmax _ hd'
    change (∑ i, F i (![C,A,B] i)) ≤ W at hz
    rw [Fin.sum_univ_three] at hz
    change F 0 C + F 1 A + F 2 B ≤ W at hz
    linarith
  have hw (A B) (h : Disjoint A B) : F 1 A + F 2 B ≤ W := by
    simpa only [show F 0 ∅ = 0 by simp [F,gain],add_zero] using hcap A B ∅ h (by simp) (by simp)
  have ho (A B) (h : Disjoint A B) (e : Fin m) (he : e ∉ A ∪ B) :
      F 1 A + F 2 B + F 0 {e} ≤ W := by
    simp at he
    exact hcap A B _ h (by simp [he]) (by simp [he])
  have h := HalfRank.background hu ht hbd (fun e => F 0 {e}) x
    (fun e => gain_nn (hv 0).1 _ _) hx hrow (fun e => (hcol e).trans (h0 e)) hw ho
  refine ⟨X,(mem_filter.mp hX).2,?_⟩
  change 6/7 * (∑ i, ∑ S, G i S * p i S) ≤ W
  rw [Fin.sum_univ_three]
  change (∑ S, G 0 S * p 0 S) ≤ ∑ e, x e * F 0 {e} at hrev
  linarith only [h,hrev]
