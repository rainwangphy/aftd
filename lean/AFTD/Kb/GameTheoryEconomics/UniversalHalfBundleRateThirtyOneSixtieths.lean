import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsHalfWinnersThirtyOneSixtieths
import AFTD.Kb.GameTheoryEconomics.MmsLossDiscountBound
import AFTD.Kb.GameTheoryEconomics.MmsHalfWinnersImproved
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRateIffAllocationPrices
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# universal_half_bundle_rate_thirty_one_sixtieths

Topic: fair_division   Node: 08b4e310c9eb

Provenance: original. Related work: OP-4106, IN-3127. Strengthens the first allocation in mms_half_winners_thirty_one_sixtieths to the conditional lottery of OP-4146, using the price equivalence from OP-4146 and the tournament estimate mms_loss_discount_bound. Compare arXiv:2612.31277, Lemma 3.1, and universal_half_bundle_rate_fifty_one_percent. See state/campaigns/subadditive_half_mms_two_fold/loss.md.

For at least two agents with arbitrary positive entitlements summing to one and normalized monotone nonnegative subadditive valuations, prescribe a probability distribution over requested bundles for each agent. Assume each good is requested by each agent with probability at most that agent’s entitlement. There is a joint lottery preserving all request distributions and granting pairwise disjoint subsets of the requests, with probability at least 31/60 of receiving at least half the requested value conditional on each request of positive probability.
-/

set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}


variable (W : Fin n → Finset α → Prop) (r : Fin n → ℝ)

def ValueCap (K : ℝ) : Prop :=
  ∀ (B : Finset (Fin n)) (S : Fin n → Finset α), (∀ i ∈ B, W i (S i)) →
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (S i) (S j)) → (∑ i ∈ B, r i) ≤ K

lemma score {K : ℝ} (cap : ValueCap W r K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) :
    (∑ i, r i * ind (W i (gets W A x i))) ≤ K := by
  simp only [MmsBids.ind, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine cap _ (gets W A x) (fun i hi => (mem_filter.mp hi).2) ?_
  intro i hi j hj ne
  refine disjoint_left.mpr fun e a b => ?_
  have u := respects W mono A x ne (mem_filter.mp hj).2
  have v := respects W mono A x ne.symm (mem_filter.mp hi).2
  exact (lt_of_le_of_lt (le_sup (f:=fun k => x k e) u) (mem_filter.mp a).2).not_ge
    (lt_of_le_of_lt (le_sup (f:=fun k => x k e) v) (mem_filter.mp b).2).le

def clipCost (l : ℝ) (x : Fin n → Bid α L) (j : Fin n) := min (3/5*r j) (l * cost (x j))

def disc (l : ℝ) (x : Fin n → Bid α L) (i j : Fin n) : ℝ :=
  if j = i ∨ j ∈ still W x i then 0 else clipCost r l x j

lemma value_test (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n)
    {l : ℝ} (hl : 0 < l) :
    l * cost (against W A x i) + l * cost (x i) +
        (if i ∈ Aᶜ then ∑ j ∈ A, disc W r l x i j else 0) ≤ ∑ j, l * cost (x j) := by
  let B := table W A x i
  have upper : cost (against W A x i) ≤ ∑ j ∈ B, cost (x j) := by
    unfold cost
    rw [sum_comm (s:=B)]
    refine sum_le_sum fun e _ => ?_
    have p : (B.sup fun j => x j e).val ≤ ∑ j ∈ B, (x j e).val := by
      by_cases h : B.Nonempty
      · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup B h (fun j => x j e)
        rw [eq]
        exact single_le_sum (f:=fun j => (x j e).val) (fun _ _ => Nat.zero_le _) hj
      rw [not_nonempty_iff_eq_empty.mp h, sup_empty, sum_empty]
      exact le_rfl
    change ((B.sup fun j => x j e).val : ℝ) ≤ _
    exact_mod_cast p
  have u : l * cost (against W A x i) ≤ ∑ j, if j ∈ B then l * cost (x j) else 0 := by
    simpa [← sum_filter, ← mul_sum] using mul_le_mul_of_nonneg_left upper hl.le
  refine le_trans (add_le_add (add_le_add u le_rfl) le_rfl) ?_
  rw [show l * cost (x i) = ∑ j, if j = i then l * cost (x j) else 0 by simp,
    show (if i ∈ Aᶜ then ∑ j ∈ A, disc W r l x i j else 0) =
      ∑ j, if i ∈ Aᶜ ∧ j ∈ A then disc W r l x i j else 0 by
      by_cases hi : i ∈ Aᶜ <;> simp [hi],
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn := mul_nonneg hl.le (cost_nonneg (x j))
  by_cases e : j = i
  · subst j
    simp [B,table]
  by_cases h : i ∈ Aᶜ ∧ j ∈ A
  · have ni := mem_compl.mp h.1
    by_cases ha : j ∈ still W x i
    · simp [B,table,disc,e,ni,h.2,ha]
    · simpa [B,table,disc,e,ni,h.2,ha,clipCost] using (min_le_right (3/5*r j) (l * cost (x j)))
  simp only [if_neg h, if_neg e,add_zero]
  split <;> first | exact nn | exact le_rfl

end
end MmsReoffer


namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

def lateValue (W : Finset α → Prop) (r b l : ℝ) (x z : Bid α L) : ℝ :=
  (1-7/10*b)*(l*cost x) - (1-3/23*b)*r*ind (W (takeSet x z)) -
    min (3/5*r) (l*cost x)/(23/5)*ind (¬ W (takeSet x z)) - b*l*cost z

variable (W : Fin n → Finset α → Prop) (r : Fin n → ℝ)

def vote (b : Fin n → ℝ) (l : ℝ) (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n) :=
  lateValue (W i) (r i) (b i) l (x i) (against W A x i)

def wt_wins (A : Finset (Fin n)) (x : Fin n → Bid α L) :=
  ∑ i, r i * ind (W i (gets W A x i))

def wt_retain (b : Fin n → ℝ) (A : Finset (Fin n)) (x : Fin n → Bid α L) :=
  ∑ i, b i * (r i * ind (W i (gets W A x i)))

def wt_refund (l : ℝ) (A : Finset (Fin n)) (x : Fin n → Bid α L) :=
  ∑ i, clipCost r l x i * ind (¬ W i (gets W A x i))

lemma wt_full (x : Fin n → Bid α L) (j : Fin n) :
    gets W univ x j = board x univ j := by
  have e : table W univ x j = univ.erase j := by ext k; simp [table]
  rw [gets,against,e,board]

lemma wt_mono (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n) :
    W i (gets W univ x i) → W i (gets W A x i) := by
  rw [wt_full]
  refine mono i _ _ ?_
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp he).2⟩
  change (table W A x i).sup (fun k => x k e) ≤ (univ.erase i).sup (fun k => x k e)
  apply Finset.sup_le
  intro j hj
  exact le_sup (f:=fun k => x k e) (mem_filter.mp hj).1

lemma wt_row (x : Fin n → Bid α L) (i : Fin n) {l : ℝ} (hl : 0 < l)
    {K : ℝ} (cap : ValueCap W r K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) :
    wt_refund W r l univ x + 3/5 * wt_wins W r univ x - 3/5 * K ≤
      (∑ j, disc W r l x i j) + l * cost (x i) +
        3/5 * (r i * ind (W i (gets W univ x i))) := by
  have bound : (∑ j ∈ still W x i, r j) ≤ K := by
    refine cap _ (board x (univ.erase i)) (fun _ h => (mem_filter.mp h).2) ?_
    exact fun _ h _ h' => boards x _ (mem_filter.mp h).1 (mem_filter.mp h').1
  have present (j : Fin n) (ne : j ≠ i) (ok : W j (gets W univ x j)) :
      j ∈ still W x i := by
    rw [wt_full] at ok
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩, mono j _ _ ?_ ok⟩
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp he).2⟩
    change ((univ.erase i).erase j).sup (fun k => x k e) ≤
      (univ.erase j).sup (fun k => x k e)
    apply Finset.sup_le
    intro k hk
    exact le_sup (f:=fun t => x t e) (mem_erase.mpr ⟨ne_of_mem_erase hk,mem_univ _⟩)
  have row : wt_refund W r l univ x + 3/5 * wt_wins W r univ x ≤
      (∑ j, disc W r l x i j) +
      (l * cost (x i) + 3/5 * (r i * ind (W i (gets W univ x i)))) +
      3/5 * (∑ j ∈ still W x i, r j) := by
    unfold wt_refund wt_wins
    rw [mul_sum,
      show l * cost (x i) + 3/5 * (r i * ind (W i (gets W univ x i))) =
        ∑ j, if j = i then l * cost (x j) + 3/5 * (r j * ind (W j (gets W univ x j))) else 0
        by simp,
      show 3/5 * (∑ j ∈ still W x i, r j) =
        ∑ j, if j ∈ still W x i then 3/5 * r j else 0 by simp [mul_sum],
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases e : j = i
    · subst j
      have out : i ∉ still W x i := by simp [still]
      by_cases h : W i (gets W univ x i)
      · simpa [disc,out,ind,h] using (show 3/5 * r i ≤ l * cost (x i) + 3/5 * r i from
          le_add_of_nonneg_left (mul_nonneg hl.le (cost_nonneg _)))
      · simpa [disc,out,ind,h,clipCost] using (min_le_right (3/5 * r i) (l * cost (x i)))
    by_cases h : W j (gets W univ x j)
    · simp [disc,e,present j e h,ind,h]
    by_cases st : j ∈ still W x i
    · simpa [disc,e,st,ind,h,clipCost] using (min_le_left (3/5 * r j) (l * cost (x j)))
    simp [disc,e,st,ind,h]
  linarith only [row,bound]

lemma wt_rows (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1)
    (x : Fin n → Bid α L) {l : ℝ} (hl : 0 < l) {K : ℝ} (cap : ValueCap W r K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) :
    wt_refund W r l univ x + 3/5 * wt_wins W r univ x - 3/5 * K ≤
      (∑ i, ∑ j, b i * disc W r l x i j) + (∑ i, b i * (l * cost (x i))) +
        3/5 * wt_retain W r b univ x := by
  have rows := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (wt_row W r x i hl cap mono) (hb i).le)
  rw [← sum_mul,hs,one_mul] at rows
  have eq (i : Fin n) (z : ℝ) : b i * (3/5 * z) = 3/5 * (b i * z) := mul_left_comm _ _ _
  simpa only [mul_add,eq,sum_add_distrib,mul_sum,wt_retain] using rows

lemma wt_test (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) {l : ℝ} (hl : 0 < l) :
    (∑ i, b i * (l * cost (against W A x i))) + (∑ i, b i * (l * cost (x i))) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, b i * disc W r l x i j) ≤ ∑ j, l * cost (x j) := by
  have t := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (value_test W r A x i hl) (hb i).le)
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter] at t
  rw [← sum_mul,hs,one_mul] at t
  simpa only [mul_sum] using t

lemma wt_sum (b : Fin n → ℝ) (l : ℝ) (A : Finset (Fin n)) (x : Fin n → Bid α L) :
    (∑ i, vote W r b l A x i) =
      (∑ i, l * cost (x i)) - 7/10 * (∑ i, b i * (l * cost (x i))) -
      wt_wins W r A x + 3/23 * wt_retain W r b A x - 5/23 * wt_refund W r l A x -
      (∑ i, b i * (l * cost (against W A x i))) := by
  unfold wt_wins wt_retain wt_refund
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold vote lateValue gets clipCost
  ring

lemma wt_arith {K C D U V H J R S P Q X Z : ℝ}
    (hD : 0 ≤ D) (hP : P + D ≤ C) (hQ : Q + D + X ≤ C)
    (hR : R + 3/5 * U - 3/5 * K ≤ Z + D + 3/5 * H)
    (hS : S ≤ R) (hV : V ≤ K) (hH : H ≤ J) :
    -K ≤ 3/23 * (C - 7/10 * D - U + 3/23 * H - 5/23 * R - P) +
      20/23 * (C - 7/10 * D - V + 3/23 * J - 5/23 * S - Q) -
      20/23 * X + 5/23 * Z := by
  linarith only [hD,hP,hQ,hR,hS,hV,hH]

lemma weighted_total (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) {l : ℝ} (hl : 0 < l)
    (hr : ∀ i, 0 ≤ r i) {K : ℝ} (cap : ValueCap W r K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) :
    -K ≤ (∑ i, (3/23 * vote W r b l univ x i + 20/23 * vote W r b l A x i)) -
      20/23 * (∑ i ∈ Aᶜ, ∑ j ∈ A, b i * disc W r l x i j) +
      5/23 * (∑ i, ∑ j, b i * disc W r l x i j) := by
  have full := wt_test W r b hb hs univ x hl
  simp only [compl_univ,sum_empty,add_zero] at full
  have nn : 0 ≤ ∑ i, b i * (l * cost (x i)) :=
    sum_nonneg fun i _ => mul_nonneg (hb i).le (mul_nonneg hl.le (cost_nonneg _))
  have refund : wt_refund W r l A x ≤ wt_refund W r l univ x :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ind_le (mt (wt_mono W mono A x i)))
      (le_min (mul_nonneg (show (0:ℝ) ≤ 3/5 by norm_num) (hr i))
        (mul_nonneg hl.le (cost_nonneg (x i))))
  have keep : wt_retain W r b univ x ≤ wt_retain W r b A x :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ind_le (wt_mono W mono A x i)) (hr i)) (hb i).le
  rw [sum_add_distrib,← mul_sum,← mul_sum,wt_sum,wt_sum]
  exact wt_arith nn full (wt_test W r b hb hs A x hl)
    (wt_rows W r b hb hs x hl cap mono) refund (score W r cap mono A x) keep

end
end MmsReoffer


namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}


def shrink (b : ℝ) := 1/(1+11/20*b)
def retain (b : ℝ) := 1-3/23*b

lemma retained {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    0 < retain b ∧ retain b ≤ 1 ∧ 0 < shrink b ∧ shrink b ≤ 1 ∧
    1-7/10*b ≤ retain b * shrink b := by
  unfold retain shrink
  refine ⟨by linarith,by linarith,by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith

lemma scaled_value {b M V : ℝ} (m : 0 ≤ M) (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : 31/60 ≤ V + shrink b*M) (hd : 2/3 ≤ V + 2*(shrink b*M)) :
    31/60 ≤ retain b*V + M := by
  have t : 31/60 + 11/20*b * (3/20) ≤ V + M := by
    have eq : (1+11/20*b)*(shrink b*M) = M := by
      unfold shrink
      field_simp
    linarith only [eq,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-11/20*b by linarith),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 11/20*b by positivity)]
  have p := (retained hb hb1).1
  have goal : 31/60 ≤ retain b*(31/60+11/20*b*(3/20)) := by
    unfold retain
    nlinarith
  exact goal.trans ((mul_le_mul_of_nonneg_left t p.le).trans (by
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left m (retained hb hb1).2.1)))

lemma wt_compare_num {A F b u g G c d e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hu : 0 < u) (hg : 0 ≤ g) (he : 0 ≤ e) (ha : 0 ≤ A)
    (hF : 0 ≤ F) (hF1 : F ≤ 1) (hd : 0 ≤ d)
    (diff : u*(A-F) ≤ d) (hg' : u*g = G)
    (hc : shrink b*g ≤ c+e) :
    retain b*u*(1-F-c+min (3/5) c / (23/5)*F) ≤
      retain b*u*(1-A) + min (3/5*u) G / (23/5)*A - (1-7/10*b)*G + d + u*e := by
  obtain ⟨p,p',r,r',k⟩ := retained hb hb1
  have q := adjust (a:=A) (f:=F) ((le_div_iff₀ hu).mpr (by linarith only [diff]))
    (div_nonneg hd hu.le) hg r' hc he hF hF1
  have eq : min (3/5*u) G = u*min (3/5) g := by
    rw [mul_min_of_nonneg _ _ hu.le, mul_comm u (3/5), hg']
  rw [eq,← hg']
  refine (mul_le_mul_of_nonneg_left q (mul_pos p hu).le).trans ?_
  have qd : retain b*u*(d/u) ≤ d := by
    rw [mul_assoc,mul_div_cancel₀ _ hu.ne']
    exact mul_le_of_le_one_left hd p'
  have qs := mul_le_of_le_one_left
    (show 0 ≤ u*min (3/5) g/(23/5)*A by
      have mm := le_min (show (0:ℝ) ≤ 3/5 by norm_num) hg
      positivity) p'
  linarith only [qd,qs,mul_le_of_le_one_left (mul_nonneg hu.le he) p',
    mul_le_mul_of_nonneg_right k (mul_nonneg hu.le hg)]

set_option maxHeartbeats 2600000 in
lemma wt_label (C : Finset α) {W : Finset α → Prop}
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (cut : ∀ S, W (C ∩ S) ∨ W (C \ S))
    (q : Bid α L → ℝ) (q0 : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (l b u : ℝ) (hl : 0 < l) (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 ≤ u) (hL : u ≤ b*l*L)
    (s : Bid α L → Bid α L)
    (hs : ∀ z, s z = z ∧ b*l*cost z < b*l*L ∨ s z = 0 ∧ b*l*L ≤ b*l*cost z)
    (V : ℝ) (best : ∀ x, (∑ z, -lateValue W u b l x z * q z) ≤ V) :
    -V ≤ l * Fintype.card α - 31/60*u + ∑ z, q z * (l*priceOn C (s z) - b*l*cost (s z)) := by
  classical
  have zero : cost (0 : Bid α L) = 0 := by simp [cost]
  have pn (z : Bid α L) : 0 ≤ priceOn C z := sum_nonneg fun _ _ => by positivity
  have nn : 0 ≤ l * Fintype.card α := by positivity
  let P := ∑ z,q z * (l*priceOn C (s z))
  let B := ∑ z,q z * (b*l*cost (s z))
  have pc : 0 ≤ P := sum_nonneg fun z _ => mul_nonneg (q0 z) (mul_nonneg hl.le (pn _))
  have zd (z) : 0 ≤ b*l*cost z - b*l*cost (s z) := by
    rcases hs z with ⟨h,_⟩|⟨h,_⟩
    · rw [h,sub_self]
    · rw [h,zero,mul_zero,sub_zero]
      exact mul_nonneg (by positivity) (cost_nonneg _)
  obtain ⟨p,p',r,r',k⟩ := retained hb hb1
  have base : B ≤ V := by
    refine le_trans ?_ (best 0)
    refine sum_le_sum fun z _ => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (q0 z)
    simp only [lateValue,zero,mul_zero,min_eq_right
      (show (0:ℝ) ≤ 3/5*u by positivity), zero_div,zero_mul]
    have g := mul_nonneg (mul_nonneg p.le hu) (ind_nonneg (W (takeSet (0 : Bid α L) z)))
    unfold retain at g
    linarith only [g,zd z]
  simp only [mul_sub,sum_sub_distrib]
  change -V ≤ l * Fintype.card α - 31/60*u + (P-B)
  rcases hu.eq_or_lt with h|up
  · linarith only [base,nn,pc,h]
  let v := l / u
  have v0 : 0 ≤ v := by unfold v; positivity
  have uv : u * v = l := by unfold v; field_simp
  let c (x : Bid α L) := shrink b * (v * priceOn C (s x))
  let f (a t z : Bid α L) := fail W C (s a) (s t) (s z)
  let E := v * Fintype.card α
  let S := (V-B + l * Fintype.card α) / (retain b * u)
  have sp : 0 ≤ S :=
    div_nonneg (add_nonneg (sub_nonneg.mpr base) nn) (mul_pos p up).le
  have ep : 0 ≤ E := by unfold E; positivity
  have rp := r.le
  have c0 (a) : 0 ≤ c a := mul_nonneg r.le (mul_nonneg v0 (pn _))
  have cmp (a t : Bid α L) (d : ℝ)
      (bd : shrink b * (v * cost (bidOn C (s a) (s t))) ≤ d+E) :
      1 - (∑ z,q z * f a t z) - d + min (3/5) d / (23/5) * (∑ z,q z * f a t z) ≤ S := by
    let x := bidOn C (s a) (s t)
    let A z := ind (¬W (takeSet x z))
    have pay (z) : u * (A z - f a t z) ≤ b*l*cost z - b*l*cost (s z) := by
      rcases hs z with ⟨h,low⟩|⟨h,high⟩
      · have sub : C.filter (fun e => s z e ≤ max (s a e) (s t e)) ⊆ takeSet x z := by
          intro e he
          obtain ⟨hc,he⟩ := mem_filter.mp he
          have lt : (z e).val < L := by
            by_contra! hh
            have ht : (L:ℝ) ≤ cost z := (show (L:ℝ) ≤ (z e).val by exact_mod_cast hh).trans
              (single_le_sum (f:=fun e => ((z e).val : ℝ)) (fun _ _ => by positivity) (mem_univ e))
            exact low.not_ge (mul_le_mul_of_nonneg_left ht (by positivity))
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          simp only [x,bidOn,if_pos hc,Fin.lt_def]
          rw [h] at he
          have hh : (z e).val ≤ max (s a e).val (s t e).val := by
            rcases le_max_iff.mp he with h|h
            · exact le_max_of_le_left h
            · exact le_max_of_le_right h
          omega
        have r : 1 ≤ ind (W (takeSet x z)) + f a t z := by
          by_cases w : W (takeSet x z)
          · rw [ind_true w]
            exact le_add_of_nonneg_right (ind_nonneg _)
          have lz : f a t z = 1 := ind_true (fun h' => w (mono _ _ sub h'))
          rw [lz]
          exact le_add_of_nonneg_left (ind_nonneg _)
        rw [h]
        have eq : A z + ind (W (takeSet x z)) = 1 := by unfold A ind; split_ifs <;> norm_num
        linarith only [mul_le_mul_of_nonneg_left r hu,congrArg (u * ·) eq]
      · have pos : 0 ≤ u * f a t z := mul_nonneg hu (ind_nonneg _)
        have pos' := mul_le_mul_of_nonneg_left (show A z ≤ 1 by unfold A ind; split <;> norm_num) hu
        rw [h,zero]
        linarith only [high,hL,pos,pos']
    have each (z) : retain b*u*(1-f a t z-d+min (3/5) d/(23/5)*f a t z) ≤
        -lateValue W u b l x z - b*l*cost (s z) + l*Fintype.card α := by
      have eq : ind (W (takeSet x z)) = 1-A z := by unfold A ind; split_ifs <;> norm_num
      have h := wt_compare_num hb hb1 up (mul_nonneg v0 (cost_nonneg x)) ep
        (show 0 ≤ A z from ind_nonneg _) (show 0 ≤ f a t z from ind_nonneg _)
        (by unfold f fail ind; split <;> norm_num) (zd z) (pay z)
        (show u*(v*cost x) = l*cost x by rw [← mul_assoc,uv]) bd
      have e : u * E = l * Fintype.card α := by unfold E; rw [← mul_assoc,uv]
      refine h.trans (le_of_eq ?_)
      unfold lateValue
      rw [eq,e]
      unfold retain A
      ring
    have bound := sum_le_sum (s:=univ) fun z _ => mul_le_mul_of_nonneg_left (each z) (q0 z)
    rw [show (∑ z, q z * (retain b*u*(1-f a t z-d+min (3/5) d/(23/5)*f a t z))) =
        retain b*u * (1 - (∑ z,q z * f a t z) - d + min (3/5) d / (23/5) * (∑ z,q z * f a t z)) by
        simp only [mul_left_comm (q _) (retain b*u), ← mul_sum]
        congr 1
        simp only [mul_add,mul_sub,mul_one,mul_left_comm (q _) (min (3/5) d/(23/5)),
          sum_add_distrib,sum_sub_distrib]
        rw [q1,← sum_mul,q1,one_mul,← mul_sum]] at bound
    conv_rhs at bound => simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    rw [← sum_mul,q1,one_mul] at bound
    apply (le_div_iff₀ (mul_pos p up)).mpr
    rw [mul_comm]
    have u' := best x
    simp only [mul_comm _ (q _)] at u'
    exact bound.trans (add_le_add (sub_le_sub u' le_rfl) le_rfl)

  have single (a) : 1 - (∑ z,q z * f a a z) - c a +
      min (3/5) (c a) / (23/5) * (∑ z,q z * f a a z) ≤ S := by
    apply cmp
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (price_bound C (s a) (s a)).2 v0) rp
    unfold c
    unfold E at *
    linarith only [t,mul_le_mul_of_nonneg_right r' ep]
  have dbl (a t') : 1 - (∑ z,q z * f a t' z) - c a - c t' ≤ S := by
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (price_bound C (s a) (s t')).1 v0) rp
    have bd : shrink b*(v * cost (bidOn C (s a) (s t'))) ≤ c a + c t' + E := by
      unfold c
      unfold E at *
      linarith only [t,mul_le_mul_of_nonneg_right r' ep]
    have g := cmp a t' _ bd
    have d := mul_nonneg (div_nonneg (le_min (show (0:ℝ) ≤ 3/5 by norm_num)
      (add_nonneg (c0 a) (c0 t'))) (show (0:ℝ) ≤ 23/5 by norm_num))
      (show 0 ≤ ∑ z,q z * f a t' z from sum_nonneg fun z _ => mul_nonneg (q0 _) (ind_nonneg _))
    linarith only [d,g]
  have le (x z y) : f x z y ≤ f x x y := by
    apply ind_le
    intro h hw
    refine h (mono _ _ ?_ hw)
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    rw [max_self] at b
    exact mem_filter.mpr ⟨a,b.trans (le_max_left _ _)⟩
  have le' (x z y) : f x z y ≤ f z z y := by
    rw [show f x z y = f z x y from swap_fail W _ (s z) (s x) (s y)]
    exact le _ _ _
  obtain ⟨hs,hd⟩ := mms_loss_discount_bound q c q0 q1 c0 f
    (fun x y => loss_pair mono cut (s x) (s x) (s y) (s y)) le
    (fun x y z => loss_three mono cut (s x) (s y) (s z))
    (fun x y z => by unfold f fail ind; split <;> simp) le' S sp single dbl
  have mean : (∑ x,q x*c x) = shrink b * (P/u) := by
    have eq (x) : q x * c x = shrink b * ((q x * (l * priceOn C (s x)))/u) := by
      unfold c v
      ring
    unfold P
    simp only [eq,← mul_sum,← sum_div]
  rw [mean] at hs hd
  have h := mul_le_mul_of_nonneg_left
    (scaled_value (div_nonneg pc up.le) hb hb1 hs hd) up.le
  have eq : u * (retain b*S + P/u) = V-B+l*Fintype.card α + P := by
    rw [mul_add, mul_div_cancel₀ _ up.ne',← mul_assoc, mul_comm u]
    exact congrArg (· + P) (mul_div_cancel₀ _ (mul_pos p up).ne')
  linarith only [h,eq]

end
end MmsReoffer

namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

abbrev Act (α : Type) (L : ℕ) := Finset α × Bid α L

def pricePay (f u : Finset α → ℝ) (l b : ℝ) (a : Act α L) (z : Bid α L) : ℝ :=
  lateValue (fun X => u a.1 ≤ f X) (u a.1) b l a.2 z

lemma mix_response (p f u : Finset α → ℝ) (l b : ℝ) (hl : 0 < l) (hb : 0 < b) (hb1 : b ≤ 1)
    (hp : p ∈ Lottery ℝ (Finset α))
    (load : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hf : Monotone f) (hu : ∀ S, 0 ≤ u S)
    (cov : ∀ S A B, S ⊆ A ∪ B → u S ≤ f A ∨ u S ≤ f B)
    (hL : ∀ S, u S ≤ b*l*L) :
    ∃ d : Act α L → ℝ, (∀ a, 0 ≤ d a) ∧ ∑ a, d a = 1 ∧
    ∀ z, ∑ a, d a * pricePay f u l b a z ≤
      l*Fintype.card α - 31/60 * ∑ S, u S * p S := by
  classical
  obtain ⟨d,q,v,d0,d1,q0,q1,lo,hi⟩ := Minimax.minimax
    (fun a : Act α L => fun z => -pricePay f u l b a z)
  refine ⟨d,d0,d1,fun z => ?_⟩
  let s (y : Bid α L) := if b*l*cost y < b*l*L then y else (0 : Bid α L)
  have hs (y) : s y = y ∧ b*l*cost y < b*l*L ∨ s y = 0 ∧ b*l*L ≤ b*l*cost y := by
    unfold s
    split
    · exact .inl ⟨rfl,by assumption⟩
    · exact .inr ⟨rfl,le_of_not_gt (by assumption)⟩
  have one (S) : -v ≤ l*Fintype.card α - 31/60*u S +
      ∑ y, q y * (l*priceOn S (s y) - b*l*cost (s y)) := by
    exact wt_label S (W:=fun A => u S ≤ f A)
      (fun A B h hw => hw.trans (hf h))
      (fun A => cov S (S ∩ A) (S \ A) (by intro e he; by_cases h : e ∈ A <;> simp [he,h])) q q0 q1
      l b (u S) hl hb hb1 (hu S) (hL S) s hs v (fun x => hi (S,x))
  have cover (x : Bid α L) : (∑ S, p S * priceOn S x) ≤ b * cost x := by
    have eq : ∀ S, p S * priceOn S x =
        ∑ e, (if e ∈ S then p S else 0) * ((x e).val : ℝ) := by
      intro S
      simp [priceOn,ite_mul,mul_sum]
    simp_rw [eq]
    rw [sum_comm]
    unfold cost
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (load e) (by positivity)
  have p1 : ∑ S, p S = 1 := hp.2
  have exp : (∑ S, p S * ∑ y, q y * (l*priceOn S (s y) - b*l*cost (s y))) ≤ 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_nonpos fun y _ => ?_
    have eq (S) : p S * (q y * (l*priceOn S (s y) - b*l*cost (s y))) =
        q y * l * (p S * priceOn S (s y)) - q y * l * (b * cost (s y)) * p S := by ring
    simp_rw [eq]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, p1,mul_one]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (cover _) (mul_nonneg (q0 _) hl.le))
  have bound := sum_le_sum (s:=univ) (fun S _ => mul_le_mul_of_nonneg_left (one S) (hp.1 S))
  have lz := lo z
  simp only [mul_neg,sum_neg_distrib] at lz
  have eq (S) : p S * (l * Fintype.card α - 31/60*u S) =
      p S * (l * Fintype.card α) - 31/60 * (u S * p S) := by ring
  simp only [mul_add, eq,sum_add_distrib,sum_sub_distrib] at bound
  rw [← sum_mul,p1,one_mul,← sum_mul,p1,one_mul,← mul_sum] at bound
  linarith only [lz,bound,exp]


variable (f u : Fin n → Finset α → ℝ)

def testW (a : Fin n → Act α L) (i : Fin n) (B : Finset α) := u i (a i).1 ≤ f i B
def testR (a : Fin n → Act α L) (i : Fin n) := u i (a i).1
def bidsOf (a : Fin n → Act α L) (i : Fin n) := (a i).2
def opponents (A : Finset (Fin n)) (a : Fin n → Act α L) :=
  against (testW f u a) A (bidsOf a)

lemma opponent_stable (A : Finset (Fin n)) (a : Fin n → Act α L) (i : Fin n) (y : Act α L) :
    opponents f u A (Function.update a i y) i = opponents f u A a i := by
  have bids : bidsOf (Function.update a i y) = Function.update (bidsOf a) i y.2 := by
    funext j
    by_cases e : j = i <;> simp [bidsOf,e]
  unfold opponents
  rw [bids, stable]
  have eq : still (testW f u (Function.update a i y)) (bidsOf a) i =
      still (testW f u a) (bidsOf a) i := by
    refine filter_congr fun j hj => ?_
    simp [testW,Function.update_of_ne (ne_of_mem_erase hj)]
  unfold against table
  rw [eq]


lemma cover_value (b : Fin n → ℝ) (p : Fin n → Finset α → ℝ)
    (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset α))
    (load : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (hf : ∀ i, Monotone (f i)) (hu : ∀ i S, 0 ≤ u i S)
    (cov : ∀ i S A B, S ⊆ A ∪ B → u i S ≤ f i A ∨ u i S ≤ f i B)
    {K : ℝ} (cap : ∀ (B : Finset (Fin n)) (S : Fin n → Finset α),
        (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (S i) (S j)) → (∑ i ∈ B, f i (S i)) ≤ K)
    {l : ℝ} (hl : 0 < l) :
    -K ≤ n * (l * Fintype.card α) - 31/60 * ∑ i, ∑ S, u i S * p i S := by
  classical
  obtain ⟨M,hm⟩ := (Set.finite_range fun z : Fin n × Finset α => u z.1 z.2 / (b z.1 * l)).bddAbove
  obtain ⟨L,lt⟩ := exists_nat_gt M
  have large (i S) : u i S ≤ b i * l * L := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (mul_pos (hb i) hl)).mp (lt_of_le_of_lt (hm ⟨(i,S),rfl⟩) lt)).le
  have one (i) : b i ≤ 1 := (single_le_sum (s:=univ) (f:=b) (fun j _ => (hb j).le) (mem_univ i)).trans hs.le
  choose d d0 d1 hd using fun i =>
    mix_response (p i) (f i) (u i) l (b i) hl (hb i) (one i) (hp i) (load i) (hf i) (hu i)
      (cov i) (L:=L) (large i)
  let w (a : Fin n → Act α L) := ∏ i, d i (a i)
  let g (a : Fin n → Act α L) i j :=
    b i * disc (testW f u a) (testR u a) l (bidsOf a) i j
  obtain ⟨A,hA⟩ := choose_color w g (fun a i => by simp [g,disc])
  let pay (B : Finset (Fin n)) (a : Fin n → Act α L) i :=
    pricePay (f i) (u i) l (b i) (a i) (opponents f u B a i)
  let R (B : Finset (Fin n)) (a : Fin n → Act α L) := ∑ i, pay B a i
  have hi (B : Finset (Fin n)) : (∑ a, w a * R B a) ≤
      n * (l * Fintype.card α) - 31/60 * ∑ i, ∑ S, u i S * p i S := by
    have test (i : Fin n) : (∑ a, w a * pay B a i) ≤
        l * Fintype.card α - 31/60 * ∑ S, u i S * p i S := by
      apply resample d d0 d1 i (fun a => pay B a i)
      intro a
      simp only [pay,Function.update_self,opponent_stable]
      exact hd i _
    unfold R
    simp only [mul_sum]
    rw [sum_comm]
    have h := sum_le_sum (s:=univ) (fun i _ => test i)
    simpa only [sum_sub_distrib, mul_sum, sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] using h
  let H (a : Fin n → Act α L) := ∑ i ∈ Aᶜ, ∑ j ∈ A, g a i j
  let Z (a : Fin n → Act α L) := ∑ i, ∑ j, g a i j
  have each (a : Fin n → Act α L) : -K ≤ 3/23*R univ a + 20/23*R A a -
      20/23*H a + 5/23*Z a := by
    have h : ValueCap (testW f u a) (testR u a) K := by
      intro B S hw sep
      exact (sum_le_sum (fun i hi => show testR u a i ≤ f i (S i) from hw i hi)).trans (cap B S sep)
    unfold R
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact weighted_total (testW f u a) (testR u a) b hb hs A (bidsOf a) hl
      (fun j => hu _ _) h (fun i S T st h => le_trans h (hf i st))
  have lo := sum_le_sum (s:=univ) fun a _ => mul_le_mul_of_nonneg_left (each a)
    (show 0 ≤ w a from prod_nonneg fun i _ => d0 _ _)
  have e : ∑ a, w a = 1 := mass d d1
  conv_lhs at lo => rw [← sum_mul,e,one_mul]
  simp only [mul_add,mul_sub,sum_sub_distrib,sum_add_distrib] at lo
  have scale (t : ℝ) (r : (Fin n → Act α L) → ℝ) :
      (∑ a,w a * (t * r a)) = t * ∑ a, w a * r a := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [scale (3/23) (R univ),scale (20/23) (R A),scale (20/23) H,scale (5/23) Z] at lo
  change (∑ a,w a * (Z a/4)) ≤ ∑ a,w a * H a at hA
  simp only [← mul_div_assoc,← sum_div] at hA
  exact lo.trans (by linarith only [hi univ,hi A,hA])

end
end MmsReoffer

theorem universal_half_bundle_rate_thirty_one_sixtieths :
    universal_half_bundle_rate (31/60) := by
  classical
  apply (universal_half_bundle_rate_iff_allocation_prices _ (by norm_num) (by norm_num)).mpr
  intro n m hn b p f u hb hs hp load hf hz hu cov
  let ok (X : Fin n → Finset (Fin m)) := ∀ i j, i ≠ j → Disjoint (X i) (X j)
  let F (X : Fin n → Finset (Fin m)) := ∑ i, f i (X i)
  have ne : (Finset.univ.filter ok).Nonempty :=
    ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => by simp⟩⟩
  obtain ⟨X,hX,best⟩ := Finset.exists_max_image _ F ne
  refine ⟨X,(Finset.mem_filter.mp hX).2,?_⟩
  have cap (B : Finset (Fin n)) (S : Fin n → Finset (Fin m))
      (dis : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (S i) (S j)) :
      (∑ i ∈ B, f i (S i)) ≤ F X := by
    let Y (j : Fin n) := if j ∈ B then S j else ∅
    have sy : ok Y := by
      intro i j ne
      unfold Y
      split_ifs with hi hj
      · exact dis i hi j hj ne
      all_goals simp
    refine le_trans (le_of_eq ?_) (best Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sy⟩))
    simp [F,Y,apply_ite,hz]
  let T := ∑ i, ∑ C, u i C * p i C
  change (31/60:ℝ) * T ≤ F X
  by_contra! bad
  let l := ((31/60:ℝ)*T - F X) / ((n:ℝ)*m+1)
  have pos : 0 < (n:ℝ)*m+1 := by positivity
  have hl : 0 < l := div_pos (sub_pos.mpr bad) pos
  have eq : l * ((n:ℝ)*m+1) = (31/60:ℝ)*T - F X := div_mul_cancel₀ _ pos.ne'
  have h := MmsReoffer.cover_value f u b p hb hs hp load hf hu cov cap hl
  rw [Fintype.card_fin] at h
  change -F X ≤ n * (l * m) - (31/60:ℝ)*T at h
  linarith only [h,hl,eq]
