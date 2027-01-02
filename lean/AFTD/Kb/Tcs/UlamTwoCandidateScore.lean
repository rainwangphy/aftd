import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMarkedScoreBound
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth

/-!
# ulam_two_candidate_score

Topic: combinatorics   Node: 47040b3a6402

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/direct-3959.md, equations (2) and (3).

In a finite weighted experiment for each nonempty block T of size at most r, choose a tuple with lower score on T among two candidates. A score at I sums the conditional second moments of the components on supports containing I through degree r. Assume nonnegative intensities with mass per block at most a relative to the ensemble, and density of the chosen values on every nonempty proper part, summed over strict superblocks, at most a. Suppose the pair on T has density at most C relative to an ordinary draw sharing a fixed proper part J(T) and independent elsewhere, including the ordinary ensemble reference in the comparison. For every t≥0, twice t times the summed weighted score of all nonempty subsets of each chosen block is bounded by (2ta+2a+t²C) times 2^r times the mean square of the original functions.
-/

set_option maxHeartbeats 2000000
namespace UChoose
open UFans UPulse UFilter Finset
open scoped BigOperators
noncomputable section
variable {ι A Ω Z : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]

def localized (I : Finset ι) (g : Ω → (ι → A) → ℝ) :=
  (∀ o x, 0 ≤ g o x) ∧ ∀ o x y, g o (mix I x y) = g o x

structure Test (B : Finset (Finset ι)) (Ω Z A : Type) [Fintype Ω] [Nonempty Ω]
    [Fintype Z] [Nonempty Z] [Fintype A] [Nonempty A] (a C : ℝ) where
  J : Finset ι → Finset ι
  p : Z → Ω
  x : Finset ι → Z → (ι → A)
  y : Finset ι → Z → (ι → A)
  w : Finset ι → Z → ℝ
  sub : ∀ T ∈ B, J T ⊂ T
  pos : ∀ T ∈ B, ∀ z, 0 ≤ w T z
  mass : ∀ T ∈ B, ∀ g : Ω → ℝ, (∀ o, 0 ≤ g o) →
    (𝔼 z, w T z * g (p z)) ≤ a * 𝔼 o, g o
  small : ∀ I : Finset ι, I.Nonempty → ∀ g : Ω → (ι → A) → ℝ, localized I g →
    (∑ T ∈ B.filter (fun T => I ⊂ T), 𝔼 z, w T z * g (p z) (x T z)) ≤
      a * 𝔼 o, 𝔼 u, g o u
  pair : ∀ T ∈ B, ∀ g : Ω → (ι → A) → (ι → A) → ℝ, (∀ o u v, 0 ≤ g o u v) →
    (∀ o u v d e, g o (mix T u d) (mix T v e) = g o u v) →
    (𝔼 z, w T z * g (p z) (x T z) (y T z)) ≤
      C * 𝔼 o, 𝔼 u, 𝔼 v, g o u (mix (J T) u v)

variable {a C : ℝ} {B : Finset (Finset ι)} (P : Test B Ω Z A a C)
  (r : ℕ) (f : Ω → (ι → A) → ℝ)

def loss (I T : Finset ι) := 𝔼 z, P.w T z * UFilter.score r (f (P.p z)) I (P.x T z)

def fee (T : Finset ι) :=
  𝔼 z, P.w T z * pin (P.J T) (UFilter.score r (f (P.p z)) T) (P.x T z)

def toll (T : Finset ι) :=
  𝔼 z, P.w T z * (UFilter.score r (f (P.p z)) T (P.x T z) * UFilter.score r (f (P.p z)) T (P.y T z) /
    pin (P.J T) (UFilter.score r (f (P.p z)) T) (P.x T z))

def partialLoss (I : Finset ι) :=
  ∑ T ∈ B.filter (fun T => I ⊂ T), loss P r f I T

def totalLoss :=
  ∑ I ∈ UFilter.active ι r, ∑ T ∈ B.filter (fun T => I ⊆ T), loss P r f I T

def meanScore (I : Finset ι) := 𝔼 o, 𝔼 x, UFilter.score r (f o) I x
lemma toll_bound (hc : 0 ≤ C) (T : Finset ι) (ht : T ∈ B) :
    toll P r f T ≤ C * meanScore r f T := by
  let g (o : Ω) (u v : ι → A) :=
    UFilter.score r (f o) T u * UFilter.score r (f o) T v / pin (P.J T) (UFilter.score r (f o) T) u
  have pos (o u v) : 0 ≤ g o u v :=
    div_nonneg (mul_nonneg (score_pos r (f o) T u) (score_pos r (f o) T v))
      (expect_nonneg fun y _ => score_pos r (f o) T (mix (P.J T) u y))
  have loc (o u v d e) : g o (mix T u d) (mix T v e) = g o u v := by
    simp only [g, mark_score_mix r (f o) (Subset.refl T), pin_stable (P.sub T ht).1]
  refine (P.pair T ht g pos loc).trans (mul_le_mul_of_nonneg_left ?_ hc)
  unfold meanScore
  refine expect_le_expect fun o _ => expect_le_expect fun u _ => ?_
  unfold g
  rw [← expect_div, ← mul_expect]
  change UFilter.score r (f o) T u * pin (P.J T) (UFilter.score r (f o) T) u /
    pin (P.J T) (UFilter.score r (f o) T) u ≤ UFilter.score r (f o) T u
  by_cases h : pin (P.J T) (UFilter.score r (f o) T) u = 0
  · rw [h, div_zero]
    exact score_pos r (f o) T u
  exact le_of_eq (mul_div_cancel_right₀ _ h)


private lemma win_real {w s u q : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hp : 0 < s → 0 < q) (hle : 0 < w → s ≤ u) (t : ℝ) :
    2*t*(w*s) ≤ w*q + t^2*(w*(s*u/q)) := by
  rcases hw.eq_or_lt with hw0 | hw'
  · simp [← hw0]
  have h : 2*t*s ≤ q + t^2*(s*u/q) := by
    rcases hs.eq_or_lt with hs0 | hs'
    · simpa [← hs0] using hq
    have qp := hp hs'
    apply le_of_mul_le_mul_right _ qp
    rw [add_mul, mul_assoc (t^2), div_mul_cancel₀ _ qp.ne']
    have hz : 0 ≤ (q-t*s)^2 + t^2*(s*(u-s)) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hs (sub_nonneg.mpr (hle hw'))))
    linarith only [hz]
  calc
    _ = w * (2*t*s) := by ring
    _ ≤ w * (q + t^2*(s*u/q)) := mul_le_mul_of_nonneg_left h hw
    _ = _ := by ring

lemma win (T : Finset ι) (ht : T ∈ B)
    (hw : ∀ z, 0 < P.w T z → UFilter.score r (f (P.p z)) T (P.x T z) ≤
      UFilter.score r (f (P.p z)) T (P.y T z)) (t : ℝ) :
    2*t*loss P r f T T ≤ fee P r f T + t^2*toll P r f T := by
  unfold loss fee toll
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun z _ => ?_
  refine win_real (P.pos T ht z) (score_pos r (f (P.p z)) T (P.x T z)) ?_ ?_ (hw z) t
  · unfold pin
    exact expect_nonneg fun _ _ => score_pos r (f (P.p z)) T _
  · intro hs
    unfold pin
    refine expect_pos' (fun _ _ => score_pos r (f (P.p z)) T _) ⟨P.x T z, mem_univ _, ?_⟩
    have hm : mix (P.J T) (P.x T z) (P.x T z) = P.x T z := by
      funext i
      simp [mix]
    rw [hm]
    exact hs

lemma fee_bound (hB : B ⊆ UFilter.active ι r) :
    (∑ T ∈ B, fee P r f T) ≤ a * (∑ T ∈ B, meanScore r f T) +
      ∑ I ∈ UFilter.active ι r, partialLoss P r f I := by
  unfold partialLoss
  simp only [sum_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T ht => ?_
  let g := fun o => 𝔼 x, UFilter.score r (f o) T x
  have hg (o) : 0 ≤ g o := expect_nonneg fun x _ => score_pos r (f o) T x
  have pm : (𝔼 z, P.w T z * g (P.p z)) ≤ a * meanScore r f T := P.mass T ht g hg
  have nm : 0 ≤ a * meanScore r f T :=
    (expect_nonneg fun z _ => mul_nonneg (P.pos T ht z) (hg (P.p z))).trans pm
  have nn (I : Finset ι) : 0 ≤ (if I ⊂ T then loss P r f I T else 0) := by
    split
    · exact expect_nonneg fun z _ =>
        mul_nonneg (P.pos T ht z) (score_pos r (f (P.p z)) I (P.x T z))
    · exact le_rfl
  by_cases hj : P.J T = ∅
  · have mix0 (x y : ι → A) : mix ∅ x y = y := by funext i; simp [mix]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun I _ => nn I))
    simpa only [fee, hj, pin, mix0, g] using pm
  have sub := P.sub T ht
  have hjr : P.J T ∈ UFilter.active ι r := by
    refine mem_erase.mpr ⟨hj, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (card_le_card sub.1).trans (mem_filter.mp (mem_erase.mp (hB ht)).2).2
  have hjl := single_le_sum (s := UFilter.active ι r)
    (f := fun I => if I ⊂ T then loss P r f I T else 0) (fun I _ => nn I) hjr
  rw [if_pos sub] at hjl
  refine le_trans ?_ (hjl.trans (le_add_of_nonneg_left nm))
  unfold fee loss
  refine expect_le_expect fun z _ => mul_le_mul_of_nonneg_left ?_ (P.pos T ht z)
  rw [mark_score_pin r _ sub.1]
  unfold UFilter.score UFilter.powerAt
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun S hS => mem_filter.mpr
      ⟨(mem_filter.mp hS).1, sub.1.trans (mem_filter.mp hS).2⟩
  · exact fun _ _ _ => expect_nonneg fun _ _ => sq_nonneg _

lemma partial_bound (I : Finset ι) (hi : I ∈ UFilter.active ι r) :
    partialLoss P r f I ≤ a * meanScore r f I :=
  P.small I (nonempty_iff_ne_empty.mpr (mem_erase.mp hi).1)
    (fun o => UFilter.score r (f o) I)
    ⟨fun o x => score_pos _ _ _ _, fun o x y => mark_score_mix _ _ (Subset.refl _) x y⟩

lemma split_loss (hB : B ⊆ UFilter.active ι r) :
    totalLoss P r f = (∑ I ∈ UFilter.active ι r, partialLoss P r f I) +
      ∑ T ∈ B, loss P r f T T := by
  unfold totalLoss partialLoss
  have eq : ∑ T ∈ B, loss P r f T T =
      ∑ I ∈ UFilter.active ι r, if I ∈ B then loss P r f I I else 0 := by
    rw [← sum_filter, show (UFilter.active ι r).filter (fun I => I ∈ B) = B from
      Finset.ext fun I => ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨hB h,h⟩⟩]
  rw [eq, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  have e : (B.filter (fun T => I ⊆ T)).erase I = B.filter (fun T => I ⊂ T) := by
    ext T
    simp only [mem_erase, mem_filter, ssubset_iff_subset_ne]
    grind
  by_cases h : I ∈ B
  · rw [if_pos h, ← e, sum_erase_add _ _ (mem_filter.mpr ⟨h, Subset.rfl⟩)]
  · rw [if_neg h, ← e, erase_eq_of_notMem (fun m => h (mem_filter.mp m).1), add_zero]

lemma score_sum : (∑ T ∈ UFilter.active ι r, meanScore r f T) ≤
    2^r * (𝔼 o, 𝔼 x, f o x ^ 2) := by
  unfold meanScore
  rw [← expect_sum_comm, mul_expect]
  exact Finset.expect_le_expect fun o _ => score_total _ _
end
end UChoose
open scoped BigOperators
open Finset UFilter UChoose

theorem ulam_two_candidate_score {ι A Ω Z : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    {a C t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C) (ht : 0 ≤ t) {r : ℕ}
    {B : Finset (Finset ι)} (hB : B ⊆ UFilter.active ι r)
    (P : UChoose.Test B Ω Z A a C) (f : Ω → (ι → A) → ℝ)
    (hw : ∀ T ∈ B, ∀ z, 0 < P.w T z →
      UFilter.score r (f (P.p z)) T (P.x T z) ≤ UFilter.score r (f (P.p z)) T (P.y T z)) :
    2*t*UChoose.totalLoss P r f ≤ (2*t*a + 2*a + t^2*C)*(2^r * (𝔼 o, 𝔼 x, f o x ^ 2)) := by
  have sb : (∑ T ∈ B, UChoose.meanScore r f T) ≤ 2^r * (𝔼 o, 𝔼 x, f o x ^ 2) := by
    refine le_trans ?_ (UChoose.score_sum r f)
    exact sum_le_sum_of_subset_of_nonneg hB fun T _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => score_pos _ _ _ _
  have p := sum_le_sum fun I hi => UChoose.partial_bound P r f I hi
  rw [← mul_sum] at p
  have pm := p.trans (mul_le_mul_of_nonneg_left (UChoose.score_sum r f) ha)
  have pf := (UChoose.fee_bound P r f hB).trans (add_le_add (mul_le_mul_of_nonneg_left sb ha) pm)
  have pt := sum_le_sum fun T ht' => UChoose.toll_bound P r f hc T ht'
  rw [← mul_sum] at pt
  have pc := pt.trans (mul_le_mul_of_nonneg_left sb hc)
  have pw := sum_le_sum fun T h => UChoose.win P r f T h (hw T h) t
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at pw
  have final := pw.trans (add_le_add pf (mul_le_mul_of_nonneg_left pc (sq_nonneg t)))
  rw [UChoose.split_loss P r f hB, mul_add]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left pm (by positivity : 0 ≤ 2*t)) final) ?_
  exact le_of_eq (by ring)
