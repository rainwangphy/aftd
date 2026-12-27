import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotterySingletonExtension
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotterySixSeventhsOfLoad
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# half_bundle_lottery_sparse_large_requests

Topic: fair_division   Node: 77280f493105

Provenance: original. Related work: OP-4146, conditional service of prescribed bundles. Compare arXiv:2612.31277 Lemma 3.1 and Appendix A for the unconditional share benchmark and universal_half_bundle_rate_iff_allocation_prices for the packing formulation. Motivated by the tight profile in experiments 80193 and 80876.

Fix natural numbers n,m, and functions v,p assigning a real number to each agent and each bundle of the m goods. Assume each v(i,∅) ≥ 0, each v(i,·) is monotone under inclusion and subadditive on unions, and each p(i,·) is a probability distribution in Lottery ℝ on all bundles. For each good e assume the sum across all agents i and bundles S containing e of p(i,S) is at most one. Also assume the sum across all i and S containing e with |S| ≥ 2 of p(i,S) is at most 1/6 for every e. For every i and e with p(i,{e}) > 0 assume the sum of p(i,S) over all bundles S with |S| ≥ 2 is at most 1/6. There is then a half-bundle lottery for v,p at rate 6/7.
-/

noncomputable section
namespace HalfTopUp
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {n m : ℕ}

def row (q : Fin n → Price m) (i) := ∑ S : Bundle m, if S ≠ ∅ then q i S else 0
def col (q : Fin n → Price m) (e : Fin m) := ∑ j, ∑ S, if e ∈ S then q j S else 0

lemma risk_le (q : Fin n → Price m) (hq : ∀ i, q i ∈ Lottery ℝ (Bundle m)) (i e) :
    risk q i e ≤ row q i + col q e := by
  have h : row q i =
      ∑ j : Fin n, ∑ S : Bundle m, if j = i ∧ S ≠ ∅ then q j S else 0 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [row]
    intro j _ hne
    simp [hne]
  rw [h,col,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have ht := (hq j).1 S
  by_cases hj : j = i
  · subst j
    by_cases he : e ∈ S <;> simp [he,ht]
  by_cases he : e ∈ S
  · simp [he,hj,ne_empty_of_mem he]
  simp [he,hj]

lemma from_load (v q : Fin n → Price m)
    (hv : ∀ i S T, v i (S ∪ T) ≤ v i S + v i T)
    (hq : ∀ i, q i ∈ Lottery ℝ (Bundle m)) (hl : ∀ e, col q e ≤ 1/6) :
    half_bundle_lottery v q (6/7) := by
  refine half_bundle_lottery_six_sevenths_of_load hv hq fun e => ?_
  have h : 6 * col q e ≤ 1 := by linarith [hl e]
  unfold col at h
  rw [mul_sum] at h
  refine le_trans (sum_le_sum fun i _ => ?_) h
  let a := ∑ S, if e ∈ S then q i S else 0
  have ha : 0 ≤ a := sum_nonneg fun S _ => by split; exact (hq i).1 S; exact le_rfl
  change 6 * a / (1 + 6 * a) ≤ 6 * a
  exact div_le_self (by positivity) (by linarith)

lemma spare (q : Fin n → Price m) (x : Mat n m)
    (hq : ∀ i, q i ∈ Lottery ℝ (Bundle m))
    (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) + row q i ≤ 1)
    (hc : ∀ e, (∑ i, x i e) + col q e ≤ 1)
    (ha : ∀ i e, 0 < x i e → row q i ≤ 1/6)
    (hb : ∀ e, col q e ≤ 1/6) :
    ∃ y : Mat n m, (∀ i e, 0 ≤ y i e) ∧ (∀ i, ∑ e, y i e ≤ 1) ∧
      (∀ e, ∑ i, y i e ≤ 1) ∧
      ∀ i e, 6/7 * x i e ≤ (1 - 6/7 * risk q i e) * y i e := by
  let d i e := 7/6 - row q i - col q e
  let y i e := x i e / d i e
  have hd (i e) (h : 0 < x i e) : 0 < d i e := by
    unfold d
    linarith only [ha i e h,hb e]
  have zero (i e) (h : x i e = 0) : y i e = 0 := by simp [y,h]
  have hn (i e) : 0 ≤ y i e := by
    rcases (hx i e).eq_or_lt with h|h
    · exact (zero i e h.symm).ge
    exact div_nonneg h.le (hd i e h).le
  have mul (i e) : d i e * y i e = x i e := by
    rcases (hx i e).eq_or_lt with h|h
    · rw [zero i e h.symm,mul_zero,h]
    exact mul_div_cancel₀ _ (hd i e h).ne'
  refine ⟨y,hn,?_,?_,?_⟩
  · intro i
    by_cases hz : ∀ e, x i e = 0
    · simp [fun e => zero i e (hz e)]
    push Not at hz
    obtain ⟨e,he⟩ := hz
    have hp := ha i e (lt_of_le_of_ne (hx i e) (Ne.symm he))
    apply le_of_mul_le_mul_left _ (show 0 < 1 - row q i by linarith)
    rw [mul_one,mul_sum]
    refine le_trans (sum_le_sum fun t _ => ?_) (le_sub_iff_add_le.mpr (hr i))
    rw [← mul i t]
    exact mul_le_mul_of_nonneg_right (by unfold d; linarith [hb t]) (hn _ _)
  · intro e
    apply le_of_mul_le_mul_left _ (show 0 < 1 - col q e by linarith [hb e])
    rw [mul_one,mul_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) (le_sub_iff_add_le.mpr (hc e))
    rcases (hx i e).eq_or_lt with h|h
    · simp [zero i e h.symm,h.symm]
    rw [← mul i e]
    exact mul_le_mul_of_nonneg_right (by unfold d; linarith [ha i e h]) (hn _ _)
  intro i e
  have h : 6/7 * d i e ≤ 1 - 6/7 * risk q i e := by
    unfold d
    linarith only [risk_le q hq i e]
  simpa only [mul_assoc,mul] using mul_le_mul_of_nonneg_right h (hn i e)

end HalfTopUp
end

open Finset

set_option maxHeartbeats 2100000 in
theorem half_bundle_lottery_sparse_large_requests
    {n m : ℕ} (v p : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ e : Fin m, (∑ i, ∑ S, if e ∈ S then p i S else 0) ≤ 1)
    (hg : ∀ e : Fin m, (∑ i, ∑ S : Finset (Fin m),
      if e ∈ S ∧ 2 ≤ S.card then p i S else 0) ≤ 1/6)
    (hm : ∀ i (e : Fin m), 0 < p i {e} →
      (∑ S : Finset (Fin m), if 2 ≤ S.card then p i S else 0) ≤ 1/6) :
    half_bundle_lottery v p (6/7) := by
  classical
  let x (i : Fin n) (e : Fin m) := p i {e}
  let q (i : Fin n) (S : Finset (Fin m)) :=
    if S = ∅ then p i ∅ + ∑ e, x i e else if 2 ≤ S.card then p i S else 0
  have hx (i e) : 0 ≤ x i e := (hp i).1 _
  have hq0 (i S) : 0 ≤ q i S := by
    unfold q
    split
    · exact add_nonneg ((hp i).1 _) (sum_nonneg fun e _ => hx i e)
    split
    · exact (hp i).1 _
    exact le_rfl
  have hs (i S) (hne : S ≠ ∅) :
      p i S = q i S + ∑ e, if {e} = S then x i e else 0 := by
    by_cases h : S.card = 1
    · obtain ⟨e,rfl⟩ := card_eq_one.mp h
      simp [q,x]
    have h' := card_pos.mpr (nonempty_of_ne_empty hne)
    have he (e : Fin m) : ({e} : Finset (Fin m)) ≠ S := by
      intro t
      exact h (by rw [← t,card_singleton])
    simp [q,hne,show 2 ≤ S.card by omega,he]
  have hr (i) : (∑ e, x i e) + HalfTopUp.row q i + p i ∅ = 1 := by
    have he (S : Finset (Fin m)) :
        (∑ e, if {e} = S then x i e else 0) + (if S ≠ ∅ then q i S else 0) +
        (if S = ∅ then p i ∅ else 0) = p i S := by
      by_cases h : S = ∅
      · subst S; simp
      simp only [if_pos h,if_neg h,add_zero]
      rw [add_comm,hs i S h]
    have hh := sum_congr (s₁:=univ) rfl (fun S _ => he S)
    rw [sum_add_distrib,sum_add_distrib,sum_comm,(hp i).2] at hh
    simpa [HalfTopUp.row] using hh
  have hq (i) : q i ∈ Lottery ℝ (Finset (Fin m)) := by
    refine ⟨hq0 i,?_⟩
    have he (S : Finset (Fin m)) : q i S = (if S ≠ ∅ then q i S else 0) +
        (if S = ∅ then q i ∅ else 0) := by by_cases h : S = ∅ <;> simp [h]
    calc
      _ = ∑ S, ((if S ≠ ∅ then q i S else 0) + (if S = ∅ then q i ∅ else 0)) :=
        sum_congr rfl fun S _ => he S
      _ = 1 := by
        rw [sum_add_distrib]
        have h0 : q i ∅ = p i ∅ + ∑ e, x i e := by simp [q]
        simp only [sum_ite_eq',mem_univ,ite_true,h0]
        unfold HalfTopUp.row at hr
        linarith only [hr i]
  have hc (e) : (∑ i, x i e) + HalfTopUp.col q e ≤ 1 := by
    unfold HalfTopUp.col
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum fun i _ => ?_) (hl e)
    have he (S : Finset (Fin m)) : (if e ∈ S then p i S else 0) =
        (if S = {e} then x i e else 0) + (if e ∈ S then q i S else 0) := by
      by_cases h : S = {e}
      · subst S; simp [q,x]
      by_cases h' : e ∈ S
      · rw [if_pos h',if_neg h,zero_add,if_pos h']
        by_cases ht : S.card = 1
        · obtain ⟨d,rfl⟩ := card_eq_one.mp ht
          exact (h (by rw [mem_singleton.mp h'])).elim
        have := card_pos.mpr (show S.Nonempty from ⟨e,h'⟩)
        simp [q,ne_empty_of_mem h',show 2 ≤ S.card by omega]
      simp [h,h']
    conv_rhs => arg 2; ext S; rw [he]
    simp [sum_add_distrib]
  have hb (e) : HalfTopUp.col q e ≤ 1/6 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun S _ => ?_) (hg e)
    by_cases h : e ∈ S
    · simp [q,h,ne_empty_of_mem h]
    simp [h]
  have ha (i e) (h : 0 < x i e) : HalfTopUp.row q i ≤ 1/6 := by
    refine le_trans (sum_le_sum fun S _ => ?_) (hm i e h)
    by_cases he : S = ∅ <;> simp [q,he]
  obtain ⟨y,hy,hy1,hy2,hy3⟩ := HalfTopUp.spare q x hq hx
    (fun i => by linarith only [hr i,(hp i).1 ∅]) hc ha hb
  exact half_bundle_lottery_singleton_extension v p q x y _ (by norm_num) (by norm_num)
    (fun i => (hv i).1) hp hq (HalfTopUp.from_load v q (fun i => (hv i).2) hq hb)
    hx hs hy hy1 hy2 hy3
