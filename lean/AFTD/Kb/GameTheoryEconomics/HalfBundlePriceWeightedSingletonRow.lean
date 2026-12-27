import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSingletonRow
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceReserveOptions
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_weighted_singleton_row

Topic: fair_division   Node: 0e4fd6b1fbc8

Provenance: helper lemma. OP-4146. Weighted one-row case of half_bundle_price_two_exception_reserve, extending half_bundle_price_singleton_row using half_bundle_price_reserve_options. Motivated by experiment 81873.

Take one background agent with nonnegative prices f and singleton weights x, of total at most one and with each weight at most 1−b−d. Two other agents have request distributions with item loads bounded by b,d respectively, b,d nonnegative with sum at most one. Their allocation prices g,h are zero on the empty set. For any two sets covering a request, one of the two sets pays at least the request price under the corresponding allocation price. Suppose total revenue from disjoint offers to the two agents, with or without a remaining good assigned to the background agent, is at most W. Then the fractional singleton revenue plus both expected request prices is at most 7W/6.
-/

noncomputable section
namespace HalfRank
open Finset HalfMenus HalfBarrier
set_option maxHeartbeats 2400000

-- F(t),G(t) masses priced at least U−t,V−t, R(t) mass of options with z_i > t. F,G nondecreasing, R nonincreasing.
-- A,B first times F>b,G>d (set to L if never; may truncate them to A+B=L if sum exceeded L).
-- 0≤s≤A≤B≤L, 0≤C=A+B≤L. s=max(0,U+V−W). 
def slack (F G R : ℝ → ℝ) (A B L z : ℝ) :=
  1 - R z +
    (if A+B < z then 4/3 - (F (z-B) + G (z-A)) else 0) +
    (if L-B < z then 4/3 - (F z + G (L-z)) else 0) +
    (if L-A < z then 4/3 - (G z + F (L-z)) else 0)

def capAt (b : ℝ) (k : ℕ) (x : ℝ) :=
  x ≤ 1 ∧ x ≤ 3*b ∧ (4 ≤ k → x ≤ 2*b) ∧ ((k:ℝ)-3)*x ≤ k*b

structure info (F G R : ℝ → ℝ) (A B L s b d : ℝ) : Prop where
  budgets : 0 ≤ b ∧ 0 ≤ d ∧ b+d ≤ 1
  cuts : 0 ≤ s ∧ s ≤ A ∧ A ≤ B ∧ A+B ≤ L
  bounds : ∀ z, 0 < z → z < L → F z ≤ 1 ∧ G z ≤ 1 ∧ R z ≤ 1
  first : ∀ t, 0 < t → t < A → F t ≤ b
  second : ∀ t, 0 < t → t < B → G t ≤ d
  double : ∀ z, L-s < z → z < L →
    F z + G z + F (L-z) + G (L-z) + R z ≤ 7/2
  rank : ∀ z, A < z → z < L → ∃ k : ℕ, 2 ≤ k ∧ R z ≤ k*(1-(b+d)) ∧
    capAt b k (F z) ∧ capAt d k (G z) ∧
    (A+B < z → ((k:ℝ)-1)*F (z-B) ≤ k*b ∧ ((k:ℝ)-1)*G (z-A) ≤ k*d)
  arm : ∀ z, L-B < z → z < L → F z + d + R z ≤ 7/3
  edge : ∀ z, L-A < z → z < L → F z + G z + b + d + R z ≤ 11/3

lemma middle_rank {k : ℕ} {b d r u v : ℝ} (hk : 2 ≤ k)
    (hr : r ≤ k*(1-(b+d))) (hr1 : r ≤ 1)
    (hu : ((k:ℝ)-1)*u ≤ k*b) (hv : ((k:ℝ)-1)*v ≤ k*d) :
    r + u + v ≤ 2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-1 by linarith only [hk'])
  linarith only [hr,hu,hv,mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hk')]

lemma high_rank {k : ℕ} {b d r u v x y : ℝ} (hk : 3 ≤ k)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1) (hbig : 5/6 < b+d)
    (hr : r ≤ k*(1-(b+d))) (hr1 : r ≤ 1)
    (hu : ((k:ℝ)-1)*u ≤ k*b) (hv : ((k:ℝ)-1)*v ≤ k*d)
    (hx : capAt b k x) (hy : capAt d k y) :
    r + u + v + x + y + (b+d) ≤ 29/6 := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hβ := add_nonneg hb hd
  by_cases h7 : 7 ≤ k
  · have h7' : (7:ℝ) ≤ k := by exact_mod_cast h7
    have hxy : 4*(x+y) ≤ 7*(b+d) := by
      apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-3 by linarith only [h7'])
      linarith only [hx.2.2.2,hy.2.2.2,
        mul_le_mul_of_nonneg_right h7' hβ]
    have hm := middle_rank (show 2 ≤ k by omega) hr hr1 hu hv
    linarith only [hxy,hm,hbd]
  have huv : 2*(u+v) ≤ 3*(b+d) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-1 by linarith only [hk'])
    linarith only [hu,hv,mul_le_mul_of_nonneg_right hk' hβ]
  by_cases h4 : 4 ≤ k
  · have h6' : (k:ℝ) ≤ 6 := by exact_mod_cast (show k ≤ 6 by omega)
    have hr' := hr.trans (mul_le_mul_of_nonneg_right h6' (sub_nonneg.mpr hbd))
    linarith only [hr',huv,hx.2.2.1 h4,hy.2.2.1 h4,hbig]
  have hk3 : k = 3 := by omega
  subst k
  norm_num at hr
  linarith only [hr,huv,hx.1,hy.1,hbig]

lemma next_cap {j : ℕ} {b d r x : ℝ} (hb : 1/6 ≤ b) (hbd : b+d ≤ 1)
    (hbig : 5/6 < b+d) (hr : r ≤ j*(1-(b+d)))
    (hshort : 1-r < b+d-5/6) (hx : capAt b j x) :
    x ≤ 2*b - (b+d-5/6) := by
  have hj : (3:ℝ) < j := by
    by_contra! h
    linarith only [hr,hshort,hbig,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hbd)]
  have hc : (j:ℝ) ≤ ((j:ℝ)-3)*(2-6*(b+d-5/6)) := by
    linarith only [hr,hshort,hbig]
  have hx' : x ≤ (2-6*(b+d-5/6))*b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hj)
    linarith only [hx.2.2.2,mul_le_mul_of_nonneg_right hc
      (show 0 ≤ b by linarith only [hb])]
  linarith only [hx',mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hbig.le)]

lemma slack_nonneg {F G R : ℝ → ℝ} {A B L s b d : ℝ}
    (h : info F G R A B L s b d) (z : ℝ) (hz : 0 < z) (hl : z < L) :
    0 ≤ slack F G R A B L z := by
  obtain ⟨hs,ha,hab,hc⟩ := h.cuts
  have hr := (h.bounds z hz hl).2.2
  have hF (hf : L-A < z) : F (L-z) ≤ b := h.first _ (by linarith) (by linarith)
  have hG (hg : L-B < z) : G (L-z) ≤ d := h.second _ (by linarith) (by linarith)
  unfold slack
  by_cases hm : A+B < z
  · rw [if_pos hm]
    obtain ⟨k,hk,hR,hx,hy,hline⟩ := h.rank z (by linarith) hl
    obtain ⟨hu,hv⟩ := hline hm
    have hmid := middle_rank hk hR hr hu hv
    have hbd := h.budgets.2.2
    by_cases hg : L-B < z
    · rw [if_pos hg]
      by_cases hf : L-A < z
      · rw [if_pos hf]
        linarith only [hmid,hx.1,hy.1,hF hf,hG hg,hbd]
      rw [if_neg hf]
      linarith only [hmid,hx.1,hx.2.1,hG hg,hbd]
    rw [if_neg hg,if_neg (show ¬ L-A < z by linarith)]
    linarith only [hmid]
  rw [if_neg hm]
  by_cases hg : L-B < z
  · rw [if_pos hg]
    by_cases hf : L-A < z
    · rw [if_pos hf]
      linarith only [h.edge z hf hl,hF hf,hG hg]
    rw [if_neg hf]
    linarith only [h.arm z hg hl,hG hg]
  rw [if_neg hg,if_neg (show ¬ L-A < z by linarith)]
  linarith only [hr]

lemma shifted_rank {F G R : ℝ → ℝ} {A B L s b d : ℝ}
    (h : info F G R A B L s b d) (z : ℝ) (hm : A+B < z) (hl : z < L) :
    R z + F (z-B) + G (z-A) + F z + G z + (b+d) ≤
      29/6 + slack F G R A B L (z-B) := by
  obtain ⟨hs,ha,hab,hc⟩ := h.cuts
  obtain ⟨hb,hd,hbd⟩ := h.budgets
  have ht : A < z-B := by linarith
  have ht0 : 0 < z-B := by linarith
  have htl : z-B < L := by linarith
  have hn := slack_nonneg h (z-B) ht0 htl
  obtain ⟨k,hk,hR,hx,hy,hline⟩ := h.rank z (by linarith) hl
  obtain ⟨hu,hv⟩ := hline hm
  have hr := (h.bounds z (by linarith) hl).2.2
  have hmid := middle_rank hk hR hr hu hv
  rcases le_or_gt (b+d) (5/6) with hlow|hbig
  · linarith only [hmid,hlow,hx.1,hy.1,hn]
  by_cases h3 : 3 ≤ k
  · exact (high_rank h3 hb hd hbd hbig hR hr hu hv hx hy).trans (le_add_of_nonneg_right hn)
  have hk2 : k = 2 := by omega
  subst k
  rcases le_or_gt (1/6) b with hb6|hb6
  · unfold slack
    rw [if_neg (show ¬ L-B < z-B by linarith),if_neg (show ¬ L-A < z-B by linarith)]
    obtain ⟨j,hj,hr',hx',_,hline'⟩ := h.rank (z-B) ht htl
    by_cases hm' : A+B < z-B
    · rw [if_pos hm']
      obtain ⟨hu',hv'⟩ := hline' hm'
      have hmid' := middle_rank hj hr' (h.bounds _ ht0 htl).2.2 hu' hv'
      linarith only [hmid,hmid',hx.1,hy.1,hbd]
    rw [if_neg hm']
    rcases le_or_gt (b+d-5/6) (1-R (z-B)) with hlong|hshort
    · linarith only [hmid,hx.1,hy.1,hlong]
    have hnext := next_cap hb6 hbd hbig hr' hshort hx'
    norm_num at hR hv
    linarith only [hR,hnext,hv,hx.1,hy.1,(h.bounds _ ht0 htl).2.2]
  linarith only [hmid,hx.2.1,hy.1,hbd,hb6,hn]

lemma pointwise {F G R : ℝ → ℝ} {A B L s b d : ℝ}
    (h : info F G R A B L s b d) :
    (∀ z, 0 < z → z < L → 0 ≤ slack F G R A B L z) ∧
    (∀ z, L-s < z → z < L → 1/6 ≤ slack F G R A B L z + slack F G R A B L (z-B)) := by
  refine ⟨slack_nonneg h,?_⟩
  intro z hz hl
  obtain ⟨hs,ha,hab,hc⟩ := h.cuts
  have hg : L-B < z := by linarith
  have hf : L-A < z := by linarith
  have hn := slack_nonneg h (z-B) (by linarith) (by linarith)
  conv_rhs =>
    lhs
    unfold slack
  rw [if_pos hg,if_pos hf]
  by_cases hm : A+B < z
  · rw [if_pos hm]
    have hG := h.second (L-z) (by linarith) (by linarith)
    have hF := h.first (L-z) (by linarith) (by linarith)
    linarith only [shifted_rank h z hm hl,hG,hF]
  rw [if_neg hm]
  linarith only [h.double z hz hl,hn]

end HalfRank
end

noncomputable section
namespace HalfRank
open Finset HalfMenus HalfBarrier MeasureTheory
set_option maxHeartbeats 2000000
variable {m : ℕ}

def mass (p u : Price m) (U t : ℝ) := tail p u (U-t)
def opts (w : Fin m → ℝ) (t : ℝ) := univ.filter fun e => t < w e
def flow (w x : Fin m → ℝ) (s t : ℝ) := if t ≤ s then (1:ℝ) else ∑ e ∈ opts w t, x e

lemma mass_mono {p u g : Price m} {b : ℝ} (hp : menu p u g b) (U : ℝ) :
    Monotone (mass p u U) := by
  intro a c hac
  unfold mass tail
  refine sum_le_sum fun S _ => ?_
  by_cases h : U-a ≤ u S
  · rw [if_pos h,if_pos ((sub_le_sub_left hac U).trans h)]
  rw [if_neg h]
  split
  · exact hp.prob.1 S
  exact le_rfl

lemma mass_bound {p u g : Price m} {b : ℝ} (hp : menu p u g b) {U L : ℝ}
    (hl : 0 ≤ L) (hu : ∀ S, u S ≤ U) :
    (∑ S, u S*p S) ≤ U-L + ∫ t in (0:ℝ)..L, mass p u U t := by
  let k (S : Bundle m) (t : ℝ) := if U-t ≤ u S then p S else 0
  have hm (S) : Monotone (k S) := by
    intro a c hac
    dsimp only [k]
    by_cases h : U-a ≤ u S
    · rw [if_pos h,if_pos ((sub_le_sub_left hac U).trans h)]
    rw [if_neg h]
    split
    · exact hp.prob.1 S
    exact le_rfl
  have hi (S) (a c : ℝ) : IntervalIntegrable (k S) volume a c := (hm S).intervalIntegrable
  have hn (S) (t) : 0 ≤ k S t := by
    dsimp only [k]
    split
    · exact hp.prob.1 S
    exact le_rfl
  have hs (S) : (u S - (U-L))*p S ≤ ∫ t in (0:ℝ)..L, k S t := by
    rcases le_total (U-u S) L with h|h
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi S 0 (U-u S)) (hi S (U-u S) L)]
      refine le_trans ?_ (le_add_of_nonneg_left
        (intervalIntegral.integral_nonneg_of_forall (sub_nonneg.mpr (hu S)) (hn S)))
      calc
        _ = ∫ _ in (U-u S)..L, p S := by
          rw [intervalIntegral.integral_const,smul_eq_mul]
          ring
        _ ≤ _ := by
          refine intervalIntegral.integral_mono_on h intervalIntegrable_const
            (hi S (U-u S) L) ?_
          intro t ht
          have hle : U-t ≤ u S := by linarith only [ht.1]
          simp only [k,if_pos hle,le_refl]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (hp.prob.1 S)).trans
        (intervalIntegral.integral_nonneg_of_forall hl (hn S))
  calc
    _ = ∑ S, ((U-L)*p S + (u S - (U-L))*p S) := by
      refine sum_congr rfl fun S _ => ?_
      ring
    _ = U-L + ∑ S, (u S - (U-L))*p S := by
      rw [sum_add_distrib,← mul_sum,hp.prob.2,mul_one]
    _ ≤ U-L + ∑ S, ∫ t in (0:ℝ)..L, k S t :=
      add_le_add le_rfl (sum_le_sum fun S _ => hs S)
    _ = _ := by
      change _ = U-L + ∫ t in (0:ℝ)..L, ∑ S, k S t
      rw [intervalIntegral.integral_finsetSum (f := k) (fun S _ => hi S 0 L)]

lemma flow_mono {x : Fin m → ℝ} (hx : ∀ e, 0 ≤ x e) (hr : (∑ e, x e) ≤ 1)
    (w : Fin m → ℝ) (s : ℝ) : Antitone (flow w x s) := by
  intro a c hac
  unfold flow
  by_cases hc : c ≤ s
  · rw [if_pos hc,if_pos (hac.trans hc)]
  rw [if_neg hc]
  by_cases ha : a ≤ s
  · rw [if_pos ha]
    exact (sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ (opts w c)) (fun e _ _ => hx e)).trans hr
  rw [if_neg ha]
  have sub : opts w c ⊆ opts w a := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,hac.trans_lt (mem_filter.mp he).2⟩
  exact sum_le_sum_of_subset_of_nonneg (f := x) sub (fun e _ _ => hx e)

lemma flow_bound {x f : Fin m → ℝ} (hx : ∀ e, 0 ≤ x e) (hr : (∑ e, x e) ≤ 1)
    {L H : ℝ} (hl : max 0 H ≤ L) (hf : ∀ e, f e + H ≤ L) :
    (∑ e, x e*f e) + H ≤ ∫ t in (0:ℝ)..L, flow (fun e => f e + H) x (max 0 H) t := by
  let s := max 0 H
  let w (e : Fin m) := f e + H
  let k (e : Fin m) (t : ℝ) := if t < w e then x e else 0
  have hm (e) : Antitone (k e) := by
    intro a c hac
    dsimp only [k]
    by_cases h : c < w e
    · rw [if_pos h,if_pos (hac.trans_lt h)]
    rw [if_neg h]
    split
    · exact hx e
    exact le_rfl
  have hi (e) (a c : ℝ) : IntervalIntegrable (k e) volume a c := (hm e).intervalIntegrable
  have hn (e) (t) : 0 ≤ k e t := by
    dsimp only [k]
    split
    · exact hx e
    exact le_rfl
  have hs (e) : x e * (w e - s) ≤ ∫ t in s..L, k e t := by
    rcases le_total s (w e) with h|h
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi e s (w e)) (hi e (w e) L)]
      refine le_trans ?_ (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg_of_forall (hf e) (hn e)))
      calc
        _ = ∫ _ in s..w e, x e := by
          rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
        _ ≤ _ := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo h intervalIntegrable_const
            (hi e s (w e)) ?_
          intro t ht
          simp only [k,if_pos ht.2,le_refl]
    · exact (mul_nonpos_of_nonneg_of_nonpos (hx e) (sub_nonpos.mpr h)).trans
        (intervalIntegral.integral_nonneg_of_forall hl (hn e))
  have hflow (a c : ℝ) : IntervalIntegrable (flow w x s) volume a c :=
    (flow_mono hx hr w s).intervalIntegrable
  have hleft : s ≤ ∫ t in (0:ℝ)..s, flow w x s t := by
    calc
      _ = ∫ _ in (0:ℝ)..s, (1:ℝ) := by
        rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on (show 0 ≤ s from le_max_left _ _)
          intervalIntegrable_const (hflow 0 s) ?_
        intro t ht
        simp only [flow,if_pos ht.2,le_refl]
  have hright : (∑ e, x e * (w e - s)) ≤ ∫ t in s..L, flow w x s t := by
    have ht : Antitone (fun t => ∑ e, k e t) :=
      fun _ _ hac => sum_le_sum fun e _ => hm e hac
    calc
      _ ≤ ∑ e, ∫ t in s..L, k e t := sum_le_sum fun e _ => hs e
      _ = ∫ t in s..L, ∑ e, k e t := by
        rw [intervalIntegral.integral_finsetSum (f := k) (fun e _ => hi e s L)]
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (show s ≤ L from hl)
          ht.intervalIntegrable (hflow s L) ?_
        intro t ht'
        rw [flow,if_neg (not_le.mpr ht'.1),opts,sum_filter]
  have hsum : (∑ e, x e * (w e - s)) = (∑ e, x e*f e) + (∑ e, x e)*(H-s) := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    dsimp only [w]
    ring
  have hk := mul_le_mul_of_nonpos_right hr (sub_nonpos.mpr (show H ≤ s from le_max_right _ _))
  change _ ≤ ∫ t in (0:ℝ)..L, flow w x s t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hflow 0 s) (hflow s L)]
  linarith only [hleft,hright,hsum,hk]

end HalfRank
end

noncomputable section
namespace HalfRank
open MeasureTheory
set_option maxHeartbeats 2000000

private lemma join_intervals {f : ℝ → ℝ}
    (hf : ∀ x y, IntervalIntegrable f volume x y) (a b c : ℝ) :
    (∫ t in a..b, f t) + (∫ t in b..c, f t) = ∫ t in a..c, f t :=
  intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b c)

-- Each active term contributes just its integral after the corresponding cut.
private lemma active_integral (c L : ℝ) (P Q : ℝ → ℝ)
    (hP : ∀ x y, IntervalIntegrable P volume x y)
    (hQ : ∀ x y, IntervalIntegrable Q volume x y) (hc : 0 ≤ c) (hL : c ≤ L) :
    (∀ x y, IntervalIntegrable (fun t => if c < t then 4/3 - (P t + Q t) else 0)
      volume x y) ∧
    (∫ t in (0:ℝ)..L, if c < t then 4/3 - (P t + Q t) else 0) =
      (L-c)*(4/3) - ((∫ t in c..L, P t) + (∫ t in c..L, Q t)) := by
  let V (t : ℝ) := 4/3 - (P t + Q t)
  have hv (x y : ℝ) : IntervalIntegrable V volume x y :=
    (intervalIntegrable_const (c := (4/3 : ℝ))).sub ((hP x y).add (hQ x y))
  have hi (x y : ℝ) :
      IntervalIntegrable (fun t => if c < t then V t else 0) volume x y := by
    have he : (fun t => if c < t then V t else 0) = (Set.Ioi c).indicator V := by
      funext t
      by_cases ht : c < t <;> simp [Set.indicator,ht]
    rw [he,intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hv x y)).indicator measurableSet_Ioi
  refine ⟨hi,?_⟩
  have hleft : (∫ t in (0:ℝ)..c, if c < t then V t else 0) = 0 := by
    calc
      _ = (∫ _ in (0:ℝ)..c, (0:ℝ)) :=
        intervalIntegral.integral_congr_Ioo_of_le hc
          (fun _ ht => if_neg (not_lt_of_ge ht.2.le))
      _ = 0 := intervalIntegral.integral_zero
  have hright : (∫ t in c..L, if c < t then V t else 0) = ∫ t in c..L, V t :=
    intervalIntegral.integral_congr_Ioo_of_le hL (fun _ ht => if_pos ht.1)
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c L)
  rw [hleft,zero_add,hright] at hsum
  refine hsum.symm.trans ?_
  unfold V
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((hP c L).add (hQ c L)),
    intervalIntegral.integral_add (hP c L) (hQ c L),intervalIntegral.integral_const,
    smul_eq_mul]

-- The paired last intervals have length s and lie on opposite sides of L-B.
private lemma paired_integral {Z : ℝ → ℝ} {L s B : ℝ}
    (hi : ∀ x y, IntervalIntegrable Z volume x y)
    (hs : 0 ≤ s) (hsB : s ≤ B) (hL : s+B ≤ L)
    (hn : ∀ z, 0 < z → z < L → 0 ≤ Z z)
    (hp : ∀ z, L-s < z → z < L → 1/6 ≤ Z z + Z (z-B)) :
    s/6 ≤ ∫ z in (0:ℝ)..L, Z z := by
  have nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
      0 ≤ ∫ z in x..y, Z z := by
    have h : (∫ _ in x..y, (0:ℝ)) ≤ ∫ z in x..y, Z z :=
      intervalIntegral.integral_mono_on_of_le_Ioo hxy intervalIntegrable_const (hi x y)
        (fun z hz => hn z (hx.trans_lt hz.1) (hz.2.trans_le hy))
    rwa [intervalIntegral.integral_zero] at h
  have hshift : IntervalIntegrable (fun t => Z (t-B)) volume (L-s) L := by
    simpa only [sub_add_cancel] using (hi (L-s-B) (L-B)).comp_sub_right B
  have hpair : (∫ _ in L-s..L, (1/6:ℝ)) ≤ ∫ z in L-s..L, Z z + Z (z-B) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
      ((hi (L-s) L).add hshift) (fun z hz => hp z hz.1 hz.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_add (hi (L-s) L) hshift,
    intervalIntegral.integral_comp_sub_right Z B] at hpair
  have hfirst := nonneg 0 (L-s-B) le_rfl (by linarith) (by linarith)
  have hgap := nonneg (L-B) (L-s) (by linarith) (by linarith) (by linarith)
  linarith only [hfirst,hgap,hpair,join_intervals hi 0 (L-s-B) (L-B),
    join_intervals hi 0 (L-B) (L-s),join_intervals hi 0 (L-s) L]

lemma integrate {F G R : ℝ → ℝ} {A B L s b d : ℝ}
    (hF : Monotone F) (hG : Monotone G) (hR : Antitone R)
    (h : info F G R A B L s b d) :
    (∫ t in (0:ℝ)..L, F t) + (∫ t in (0:ℝ)..L, G t) + (∫ t in (0:ℝ)..L, R t) ≤
      7/3*L - s/6 := by
  obtain ⟨hs,hsa,hab,hl⟩ := h.cuts
  obtain ⟨hn,hp⟩ := pointwise h
  have iF (x y : ℝ) : IntervalIntegrable F volume x y := hF.intervalIntegrable
  have iG (x y : ℝ) : IntervalIntegrable G volume x y := hG.intervalIntegrable
  have iR (x y : ℝ) : IntervalIntegrable R volume x y := hR.intervalIntegrable
  have mF : Monotone (fun z => F (z-B)) := by
    intro x y hxy
    exact hF (show x-B ≤ y-B by linarith only [hxy])
  have mG : Monotone (fun z => G (z-A)) := by
    intro x y hxy
    exact hG (show x-A ≤ y-A by linarith only [hxy])
  have rF : Antitone (fun z => F (L-z)) := by
    intro x y hxy
    exact hF (show L-y ≤ L-x by linarith only [hxy])
  have rG : Antitone (fun z => G (L-z)) := by
    intro x y hxy
    exact hG (show L-y ≤ L-x by linarith only [hxy])
  have i₀ (x y : ℝ) : IntervalIntegrable (fun z => 1 - R z) volume x y :=
    (intervalIntegrable_const (c := (1:ℝ))).sub (iR x y)
  obtain ⟨i₁,e₁⟩ := active_integral (A+B) L (fun z => F (z-B)) (fun z => G (z-A))
    (fun _ _ => mF.intervalIntegrable) (fun _ _ => mG.intervalIntegrable) (by linarith) hl
  obtain ⟨i₂,e₂⟩ := active_integral (L-B) L F (fun z => G (L-z))
    iF (fun _ _ => rG.intervalIntegrable) (by linarith) (by linarith)
  obtain ⟨i₃,e₃⟩ := active_integral (L-A) L G (fun z => F (L-z))
    iG (fun _ _ => rF.intervalIntegrable) (by linarith) (by linarith)
  have hi (x y : ℝ) : IntervalIntegrable (slack F G R A B L) volume x y :=
    (((i₀ x y).add (i₁ x y)).add (i₂ x y)).add (i₃ x y)
  have hz := paired_integral hi hs (hsa.trans hab) (by linarith : s+B ≤ L) hn hp
  -- In the three active terms each function occurs on three consecutive intervals.
  rw [intervalIntegral.integral_comp_sub_right F B,
    intervalIntegral.integral_comp_sub_right G A,add_sub_cancel_right,add_sub_cancel_left] at e₁
  rw [intervalIntegral.integral_comp_sub_left G L,sub_self,sub_sub_cancel] at e₂
  rw [intervalIntegral.integral_comp_sub_left F L,sub_self,sub_sub_cancel] at e₃
  unfold slack at hz
  rw [intervalIntegral.integral_add (((i₀ 0 L).add (i₁ 0 L)).add (i₂ 0 L)) (i₃ 0 L),
    intervalIntegral.integral_add ((i₀ 0 L).add (i₁ 0 L)) (i₂ 0 L),
    intervalIntegral.integral_add (i₀ 0 L) (i₁ 0 L),e₁,e₂,e₃,
    intervalIntegral.integral_sub intervalIntegrable_const (iR 0 L),
    intervalIntegral.integral_const,smul_eq_mul] at hz
  linarith only [hz,join_intervals iF 0 A (L-B),join_intervals iF 0 (L-B) L,
    join_intervals iG 0 B (L-A),join_intervals iG 0 (L-A) L]

end HalfRank
end

noncomputable section
namespace HalfRank
open MeasureTheory Finset HalfMenus HalfBarrier
set_option maxHeartbeats 2100000
variable {m : ℕ} {p u g : Price m} {b L s : ℝ}

lemma tall {F G R : ℝ → ℝ} (hf : Monotone F) (hg : Monotone G) (hr : Antitone R)
    (hs : s ≤ L) (hs' : L ≤ 2*s)
    (hmid : ∀ z, L-s < z → z < s → F z + G z + R z ≤ 2)
    (hend : ∀ z, s < z → z < L →
      F z + G z + R z + (F (L-z) + G (L-z) + R (L-z)) ≤ 9/2) :
    (∫ t in (0:ℝ)..L, F t) + (∫ t in (0:ℝ)..L, G t) + (∫ t in (0:ℝ)..L, R t) ≤
      7/3*L - s/6 := by
  let H (t : ℝ) := F t + G t + R t
  have hi (a b : ℝ) : IntervalIntegrable H volume a b :=
    (hf.intervalIntegrable.add hg.intervalIntegrable).add hr.intervalIntegrable
  have h1 : (∫ t in L-s..s, H t) ≤ ∫ _t in L-s..s, (2:ℝ) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hi _ _) intervalIntegrable_const
      (fun t ht => hmid t ht.1 ht.2)
  have hI : IntervalIntegrable (fun t => H (L-t)) volume s L := by
    have hF : Antitone (fun t => F (L-t)) := fun _ _ h => hf (sub_le_sub_left h _)
    have hG : Antitone (fun t => G (L-t)) := fun _ _ h => hg (sub_le_sub_left h _)
    have hR : Monotone (fun t => R (L-t)) := fun _ _ h => hr (sub_le_sub_left h _)
    exact (hF.intervalIntegrable.add hG.intervalIntegrable).add hR.intervalIntegrable
  have h2 : (∫ t in s..L, (H t + H (L-t))) ≤ ∫ _t in s..L, (9/2:ℝ) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hs ((hi _ _).add hI) intervalIntegrable_const
      (fun t ht => hend t ht.1 ht.2)
  rw [intervalIntegral.integral_add (hi s L) hI,intervalIntegral.integral_comp_sub_left H L,sub_self] at h2
  simp only [intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  rw [← intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable,
    ← intervalIntegral.integral_add (hf.intervalIntegrable.add hg.intervalIntegrable) hr.intervalIntegrable]
  change (∫ t in (0:ℝ)..L, H t) ≤ _
  linarith only [hs',h1,h2,intervalIntegral.integral_add_adjacent_intervals (hi 0 (L-s)) (hi _ s),
    intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi _ L)]

def cutAt (F : ℝ → ℝ) (b s L A : ℝ) :=
  s ≤ A ∧ A ≤ L ∧ (∀ t, 0 < t → t < A → F t ≤ b) ∧ (A < L → b < F A)

lemma cutting (hp : menu p u g b) {U : ℝ} (hu : ∀ S, u S ≤ U) (hs : s ≤ L)
    (hx : ∀ t, 0 ≤ t → t < s → mass p u U t ≤ b) :
    ∃ A, cutAt (mass p u U) b s L A := by
  let D := univ.filter fun S => U-u S < L ∧ b < mass p u U (U-u S)
  have aux (t : ℝ) (ht : t < L) (h : b < mass p u U t) : ∃ S ∈ D, U-u S ≤ t := by
    let M := univ.filter fun S => U-t ≤ u S
    have hn : M.Nonempty := by
      by_contra he
      have hz (S) : ¬U-t ≤ u S := fun h' => he ⟨S,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
      simp [mass,tail,hz] at h
      linarith [hp.nn]
    obtain ⟨S,hS,hmin⟩ := exists_min_image M u hn
    have hS' : U-u S ≤ t := by linarith [(mem_filter.mp hS).2]
    refine ⟨S,mem_filter.mpr ⟨mem_univ _,hS'.trans_lt ht,lt_of_lt_of_le h ?_⟩,hS'⟩
    unfold mass tail
    refine sum_le_sum fun T _ => ?_
    by_cases hT : U-t ≤ u T
    · rw [if_pos hT,if_pos (by linarith only [hmin T (mem_filter.mpr ⟨mem_univ _,hT⟩)] : U-(U-u S) ≤ u T)]
    rw [if_neg hT]
    split; exact hp.prob.1 _; exact le_rfl
  by_cases hd : D.Nonempty
  · obtain ⟨S,hS,hmin⟩ := exists_min_image D (fun S => U-u S) hd
    obtain ⟨_,hl,hb⟩ := mem_filter.mp hS
    refine ⟨U-u S,le_of_not_gt (fun h' => hb.not_ge (hx _ (sub_nonneg.mpr (hu S)) h')),hl.le,?_,fun _ => hb⟩
    intro t _ ht
    by_contra! he
    obtain ⟨T,hT,hT'⟩ := aux t (ht.trans hl) he
    exact ht.not_ge ((hmin T hT).trans hT')
  refine ⟨L,hs,le_rfl,?_,fun h => (lt_irrefl _ h).elim⟩
  intro t _ ht
  by_contra! he
  obtain ⟨T,hT,_⟩ := aux t ht he
  exact hd ⟨T,hT⟩

end HalfRank
end

noncomputable section
namespace HalfRank
open MeasureTheory Finset HalfMenus HalfBarrier
set_option maxHeartbeats 2400000
variable {m : ℕ} {p q u v g h : Price m} {b d L s W : ℝ} {w x : Fin m → ℝ}

lemma edge_bound {k : ℕ} {r y z : ℝ} (hbd : b+d ≤ 1) (hr : r ≤ k*(1-(b+d))) (hr1 : r ≤ 1)
    (hy : capAt b k y) (hz : capAt d k z) :
    y+z+b+d+r ≤ 11/3 := by
  by_cases h0 : k ≤ 3
  · have hk : (k:ℝ) ≤ 3 := by exact_mod_cast h0
    linarith only [hr,hr1,hy.1,hz.1,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hbd)]
  by_cases h1 : k ≤ 8
  · have hk : (k:ℝ) ≤ 8 := by exact_mod_cast h1
    linarith only [hr,hr1,hy.2.2.1 (by omega),hz.2.2.1 (by omega),
      mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hbd)]
  have hk : (9:ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
  have hl : 2*(y+z) ≤ 3 := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-3 by linarith)
    linarith only [hk,hy.2.2.2,hz.2.2.2,mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  linarith only [hl,hr1,hbd]

lemma cap_at (hp : menu p u g b) {S T : Bundle m} {a c : ℝ} (ha : 0 < a) (hk : 2 ≤ T.card)
    (H : barrier g h a c T) (hr : under h c S) :
    capAt b T.card (tail p u a) :=
  ⟨hp.atMost a,small hp ha hk H hr,fun h4 => middle hp ha h4 H hr,broad hp ha H hr⟩

structure profile (F G R : ℝ → ℝ) (b d s L : ℝ) : Prop where
  budgets : 0 ≤ b ∧ 0 ≤ d ∧ b+d ≤ 1
  levels : 0 ≤ s ∧ s ≤ L
  bound : ∀ t, F t ≤ 1 ∧ G t ≤ 1 ∧ R t ≤ 1
  mono : Monotone F ∧ Monotone G ∧ Antitone R
  top : ∀ z, 0 ≤ z → z < s → F z ≤ b ∧ G z ≤ d
  strong : ∀ z, s < z → z < L → L-s < z →
    F z + G z + F (L-z) + G (L-z) + R z ≤ 7/2
  level : ∀ z, s < z → z < L →
    F z + d + R z ≤ 7/3 ∧
    ∃ k : ℕ, 2 ≤ k ∧ R z ≤ k*(1-(b+d)) ∧ capAt b k (F z) ∧ capAt d k (G z) ∧
      ∀ t r, 0 ≤ t → 0 ≤ r → t + r = z → b < F t → d < G r →
        ((k:ℝ)-1)*F t ≤ k*b ∧ ((k:ℝ)-1)*G r ≤ k*d

lemma from_menu (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (hx : ∀ e, 0 ≤ x e) (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + w e ≤ W)
    {U V : Bundle m} (hs : s = max 0 (u U + v V - W))
    (hs' : s ≤ L) (hu : L ≤ u U) (hv : L ≤ v V)
    {y : Fin m → ℝ} (hy : ∀ e, y e = w e + (u U + v V - W))
    (hk : ∀ z, z < L → 2 ≤ (opts y z).card) :
    profile (mass p u (u U)) (mass q v (v V)) (flow y x s) b d s L := by
  have hz0 : 0 ≤ s := by rw [hs]; exact le_max_left _ _
  have hflow := flow_mono hx hr y s
  have ht (z) : flow y x s z ≤ 1 := by
    unfold flow
    split; exact le_rfl
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hx e)) hr
  have capz (z) (hz : s < z) :
      flow y x s z ≤ (opts y z).card * (1-(b+d)) := by
    rw [flow,if_neg hz.not_ge]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=opts y z) (fun e _ => hc e))
  have forced (z a c : ℝ) (he : a+c = u U + v V - z) : barrier g h a c (opts y z) := by
    intro A B hA hB hdis e hmem
    have het := (mem_filter.mp hmem).2
    by_contra hn
    linarith only [hy e,he,hA,hB,het,ho A B hdis e hn]
  have hw' : ∀ A B, Disjoint A B → h A + g B ≤ W :=
    fun A B hd => by rw [add_comm]; exact hw _ _ hd.symm
  refine ⟨⟨hp.nn,hq.nn,hbd⟩,⟨hz0,hs'⟩,fun t => ⟨hp.atMost _,hq.atMost _,ht t⟩,
    ⟨mass_mono hp _,mass_mono hq _,hflow⟩,?_,?_,?_⟩
  · intro z hz hz'
    have h0 : z < u U + v V - W := (lt_max_iff.mp (hz'.trans_eq hs)).resolve_left hz.not_gt
    unfold mass
    exact ⟨HalfBarrier.top hp (hq.cover V) hw (by linarith),HalfBarrier.top hq (hp.cover U) hw' (by linarith)⟩
  · intro z hz hzl hz'
    have h0 : L-z < u U + v V - W := by
      apply (lt_max_iff.mp (show L-z < max 0 (u U+v V-W) by rw [← hs]; linarith)).resolve_left
      linarith
    have hh := doubleCharge hp hq (a:=u U-z) (c:=v V-z) (a':=u U-(L-z)) (c':=v V-(L-z))
      (by linarith) (by linarith) (hk z hzl) (U:=U) (V:=V) (hp.cover U) (hq.cover V)
      (forced z _ _ (by ring)) (forced z _ _ (by ring)).flip hw
      (by linarith) (by linarith) (by linarith) (by linarith) (ht z) (Or.inl (capz z hz)) hbd
    unfold mass
    linarith only [hh]
  intro z hz hzl
  have H := forced z (u U-z) (v V) (by ring)
  have K := (forced z (u U) (v V-z) (by ring)).flip
  have ha : 0 < u U-z := by linarith
  have hc' : 0 < v V-z := by linarith
  refine ⟨?_,_,hk z hzl,capz z hz,cap_at hp ha (hk z hzl) H (hq.cover V),
    cap_at hq hc' (hk z hzl) K (hp.cover U),?_⟩
  · unfold mass
    linarith only [arm hp ha (hk z hzl) H (hq.cover V) (ht z) (Or.inl (capz z hz)) hbd]
  intro t r ht1 hr1 he ht' hr'
  have H' := forced z (u U-t) (v V-r) (by linarith)
  have ht0 : 0 < u U-t := by linarith
  exact ⟨both hp hq ht0 ht' hr' H',both hq hp (by linarith) hr' ht' H'.flip⟩

end HalfRank
end

noncomputable section
namespace HalfRank
open MeasureTheory Finset HalfMenus HalfBarrier
set_option maxHeartbeats 2000000
variable {F G R : ℝ → ℝ} {s L A B b d : ℝ}

lemma ordered (h : profile F G R b d s L) (ha : cutAt F b s L A) (hb : cutAt G d s L B)
    (hab : A ≤ B) :
    (∫ t in (0:ℝ)..L, F t) + (∫ t in (0:ℝ)..L, G t) + (∫ t in (0:ℝ)..L, R t) ≤
      7/3*L - s/6 := by
  obtain ⟨hf,hg,hr⟩ := h.mono
  obtain ⟨hs,hs'⟩ := h.levels
  obtain ⟨h1,h2,h3,h4⟩ := ha
  obtain ⟨h5,h6,h7,h8⟩ := hb
  rcases le_or_gt L (2*s) with hL|hL
  · apply tall hf hg hr hs' hL
    · intro z h0 hz
      obtain ⟨hx,hy⟩ := h.top z (by linarith) hz
      linarith only [hx,hy,(h.bound z).2.2,h.budgets.2.2]
    intro z hz hz'
    linarith only [h.strong z hz hz' (by linarith), (h.bound (L-z)).2.2]
  let a := min A (L/2)
  let c := min B (L-a)
  have ha1 : s ≤ a := le_min h1 (by linarith)
  have ha2 : a ≤ A := min_le_left _ _
  have ha3 : a ≤ L/2 := min_le_right _ _
  have hc1 : a ≤ c := le_min (ha2.trans hab) (by linarith)
  have hc2 : c ≤ B := min_le_left _ _
  have hc3 : c ≤ L-a := min_le_right _ _
  refine integrate (A:=a) (B:=c) (b:=b) (d:=d) hf hg hr
    ⟨h.budgets,⟨hs,ha1,hc1,by linarith⟩,fun z _ _ => h.bound z,
      fun t h0 ht => h3 _ h0 (ht.trans_le ha2),fun t h0 ht => h7 _ h0 (ht.trans_le hc2),
      fun z hz hz' => h.strong z (by linarith) hz' hz,?_,?_,?_⟩
  · intro z hz hz'
    obtain ⟨k,hk,hr',hF,hG,hj⟩ := (h.level z (ha1.trans_lt hz) hz').2
    refine ⟨k,hk,hr',hF,hG,?_⟩
    intro hj'
    have he : c = B := min_eq_left (by
      by_contra! hn
      have hq : c = L-a := min_eq_right hn.le
      linarith)
    have he' : a = A := min_eq_left (by
      by_contra! hn
      have hq : a = L/2 := min_eq_right hn.le
      linarith)
    have hfa : b < F a := by rw [he']; exact h4 (by linarith)
    have hgc : d < G c := by rw [he]; exact h8 (by linarith)
    have hfz := hfa.trans_le (hf (show a ≤ z-c by linarith))
    have hgz := hgc.trans_le (hg (show c ≤ z-a by linarith))
    exact ⟨(hj (z-c) c (by linarith) (by linarith) (by ring) hfz hgc).1,
      (hj a (z-a) (by linarith) (by linarith) (by ring) hfa hgz).2⟩
  · intro z hz hz'
    exact (h.level z (by linarith) hz').1
  intro z hz hz'
  obtain ⟨k,hk,hr',hF,hG,hj⟩ := (h.level z (by linarith) hz').2
  exact edge_bound h.budgets.2.2 hr' (h.bound z).2.2 hF hG

variable {m : ℕ} {p q u v g h : Price m} {W : ℝ} {w x : Fin m → ℝ}

lemma equal_tops (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (hx : ∀ e, 0 ≤ x e) (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + w e ≤ W)
    {e y : Fin m} (hne : e ≠ y) (he : ∀ z, w z ≤ w e) (hy : w y = w e) (hw0 : 0 ≤ w e) :
    (∑ z, x z*w z) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6*W := by
  obtain ⟨U,_,hu⟩ := exists_max_image univ u univ_nonempty
  obtain ⟨V,_,hv⟩ := exists_max_image univ v univ_nonempty
  have hn : 0 ≤ W := by linarith only [hw ∅ ∅ (by simp),hp.base,hq.base]
  have hcap : cap g h {e,y} W (W-w e) := by
    refine ⟨hw,fun A B hAB z hz hz' => ?_⟩
    have hm : w z = w e := by simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> simp [hy]
    linarith only [ho A B hAB z hz',hm]
  have hk : 2 ≤ ({e,y} : Bundle m).card := by simp [hne]
  have h1 := hcap.peak hk hq.base (hp.cover U)
  have h2 := hcap.flip.peak hk hp.base (hq.cover V)
  let H := u U + v V - W
  let D := w e + H
  let s' := max 0 H
  have hu' : ∀ S, u S ≤ u U := fun S => hu S (mem_univ S)
  have hv' : ∀ S, v S ≤ v V := fun S => hv S (mem_univ S)
  by_cases h0 : D ≤ 0
  · have h3 := rev.le hp (u U)
    have h4 := rev.le hq (v V)
    rw [rev.eq p u hu'] at h3
    rw [rev.eq q v hv'] at h4
    have h5 : (∑ z, x z * w z) ≤ w e := by
      calc
        _ ≤ ∑ z, x z * w e := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (he z) (hx z)
        _ ≤ w e := by rw [← sum_mul]; exact mul_le_of_le_one_left hw0 hr
    unfold D H at h0
    linarith only [hn,h3,h4,h5,h0]
  have hL : 0 ≤ D := (lt_of_not_ge h0).le
  have huL : D ≤ u U := by unfold D H; linarith
  have hvL : D ≤ v V := by unfold D H; linarith
  have hs : s' ≤ D := max_le hL (by unfold D; linarith)
  let r (z) := w z + H
  have hz (z) (hz : z < D) : 2 ≤ (opts r z).card := by
    apply one_lt_card_iff.mpr
    exact ⟨e,y,by simp [opts,r,show z < w e + H from hz],by simp [opts,r,hy,show z < w e + H from hz],hne⟩
  have hP := from_menu hp hq hbd hx hr hc hw ho (U:=U) (V:=V) (s:=s') rfl hs huL hvL
    (fun z => rfl) hz
  have hQ := from_menu hq hp (show d+b ≤ 1 by linarith) hx hr
    (fun z => by linarith [hc z]) (W:=W) (g:=h) (h:=g) (w:=w)
    (fun A B hAB => by rw [add_comm]; exact hw B A hAB.symm)
    (fun A B hAB z hz => by
      rw [union_comm] at hz
      linarith only [ho B A hAB.symm z hz])
    (U:=V) (V:=U) (s:=s') (by unfold s' H; rw [add_comm (u U)]) hs hvL huL
    (fun z => by unfold r H; ring) hz
  obtain ⟨a,ha⟩ := cutting hp hu' hs (fun t h0 ht => (hP.top t h0 ht).1)
  obtain ⟨c,hc'⟩ := cutting hq hv' hs (fun t h0 ht => (hP.top t h0 ht).2)
  have hin : (∫ t in (0:ℝ)..D, mass p u (u U) t) + (∫ t in (0:ℝ)..D, mass q v (v V) t) +
      (∫ t in (0:ℝ)..D, flow r x s' t) ≤ 7/3*D - s'/6 := by
    rcases le_total a c with hle|hle
    · exact ordered hP ha hc' hle
    rw [add_comm (∫ t in (0:ℝ)..D, mass p u (u U) t)]
    exact ordered hQ hc' ha hle
  have h3 := mass_bound hp hL hu'
  have h4 := mass_bound hq hL hv'
  have h5 := flow_bound (f:=w) (H:=H) hx hr hs (fun z => add_le_add (he z) le_rfl)
  change (∑ z, x z * w z) + H ≤ ∫ t in (0:ℝ)..D, flow r x s' t at h5
  have ht : H ≤ s' := le_max_right _ _
  have hid : H = u U + v V - W := rfl
  linarith only [hin,h3,h4,h5,ht,hid,huL,hvL]

end HalfRank
end

noncomputable section
namespace HalfRank
open Finset HalfMenus HalfBarrier
set_option maxHeartbeats 1600000
variable {m : ℕ} {g h p q u v : Price m} {b d W C : ℝ}

lemma preferred (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (f x : Fin m → ℝ) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + f e ≤ W)
    (e y : Fin m) (hey : e ≠ y) (he : ∀ z, f z ≤ f e) (hy : ∀ z, z ≠ e → f z ≤ f y) :
    (∑ z, x z * f z) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6 * W := by
  let L := f e - f y
  have hl : 0 ≤ L := sub_nonneg.mpr (he y)
  let w z := if z = e then f y else f z
  have heq : w e = f y := if_pos rfl
  have hle (z) : w z ≤ w e := by
    rw [heq]
    unfold w
    split; exact le_rfl; exact hy _ (by assumption)
  have hf' (z) : w z ≤ f z := by unfold w; split; subst z; exact he _; exact le_rfl
  have hw' (A B : Bundle m) (hd : Disjoint A B) :
      net g e L A + net h e L B ≤ W-L :=
    deduct e hl A B hd (fun X _ Y _ hxy => hw X Y hxy)
      (fun X _ Y _ hxy hn => by unfold L; linarith only [ho X Y hxy e hn,hf y])
  have ho' (A B : Bundle m) (hd : Disjoint A B) (z) (hz : z ∉ A ∪ B) :
      net g e L A + net h e L B + w z ≤ W-L := by
    rw [← le_sub_iff_add_le,show W-L-w z = W-w z-L by ring]
    refine deduct e hl A B hd ?_ ?_
    · intro X ha Y hb hxy
      have hn : z ∉ X ∪ Y := fun he => hz ((union_subset_union ha hb) he)
      linarith only [ho X Y hxy z hn,hf' z]
    intro X _ Y _ hxy hn
    unfold L
    linarith only [ho X Y hxy e hn,hle z,heq]
  have hres := equal_tops (trim hp e hl) (trim hq e hl) hbd hx hr hc hw' ho'
    hey hle (by simp [w]) (by rw [heq]; exact hf y)
  have hrev : (∑ z, x z * f z) ≤ (∑ z, x z * w z) + L * x e := by
    have htmp : L * x e = ∑ z, if z = e then L*x z else 0 := by simp
    rw [htmp,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z = e
    · subst z; rw [if_pos rfl,heq]; unfold L; exact le_of_eq (by ring)
    simp [hz,w]
  linarith only [hrev,hres,lost hp e hl,lost hq e hl,mul_le_mul_of_nonneg_left (hc e) hl,hl]

lemma background (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (f x : Fin m → ℝ) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + f e ≤ W) :
    (∑ z, x z * f z) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6 * W := by
  have hn : 0 ≤ W := by linarith only [hw ∅ ∅ (by simp),hp.base,hq.base]
  by_cases hne : (univ : Bundle m).Nonempty
  · obtain ⟨e,_,he⟩ := exists_max_image univ f hne
    by_cases h' : (univ.erase e).Nonempty
    · obtain ⟨y,hy,hmax⟩ := exists_max_image _ f h'
      exact preferred hp hq hbd f x hf hx hr hc hw ho e y (mem_erase.mp hy).1.symm
        (fun z => he z (mem_univ _)) (fun z hz => hmax z (mem_erase.mpr ⟨hz,mem_univ _⟩))
    have hx' : (∑ z, x z * f z) = x e * f e := by
      apply sum_eq_single_of_mem e (mem_univ _)
      intro z hz hne
      exact (h' ⟨z,mem_erase.mpr ⟨hne,hz⟩⟩).elim
    have hnet := credited (trim hp e (hf e)) (trim hq e (hf e)) hbd (W:=W-f e)
      (fun X Y hd => deduct e (hf e) X Y hd (fun A _ B _ h => hw A B h)
        (fun A _ B _ h hh => by linarith only [ho A B h e hh]))
    linarith only [hx',hn,hnet,lost hp e (hf e),lost hq e (hf e),mul_le_mul_of_nonneg_left (hc e) (hf e)]
  rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
  linarith only [hn,credited hp hq hbd hw]

end HalfRank
end

open Finset

theorem half_bundle_price_weighted_singleton_row
    {m : ℕ} (b d W : ℝ) (f x : Fin m → ℝ) (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + f e ≤ W) :
    (∑ e, x e * f e) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6 * W := by
  exact HalfRank.background ⟨hb,hp,hp',hg0,hs⟩ ⟨hd,hq,hq',hh0,ht⟩ hbd f x hf hx hr hc hw ho
