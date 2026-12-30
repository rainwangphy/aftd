import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeMenuEntryLevels
import AFTD.Kb.Tcs.MultislopeLogGridSchedule
import AFTD.Kb.Tcs.MultislopeTimedBill
import AFTD.Kb.Tcs.MultislopeTimedFlow
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.Tcs.MultislopeRandomBound
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_timed_menu

Topic: online_algorithms   Node: 5b4f2f6c411a

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

Given a menu with m≥1 upgrades and R>1, suppose every strictly increasing level list from zero with between 1 and m positive entries admits a finite timed flow at R with zero allowance. Then the menu admits a finite schedule mixture with competitive ratio at most R.
-/

namespace SkiBridge
open Finset SkiClock Filter Topology

variable {n : ℕ} {b l : ℕ → ℝ}

noncomputable def purchases (n : ℕ) (b t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 n, if 0 ≤ t i then b i else 0

lemma cost_cap (hm : multislope_menu n b l) (t : ℕ → ℝ) (T : ℝ) :
    multislope_schedule_cost n b l t T ≤ purchases n b t + rent n l t T := by
  unfold multislope_schedule_cost purchases rent
  rw [add_assoc]
  apply add_le_add_left
  apply sum_le_sum
  intro i hi
  have hp := price hm (mem_Icc.mp hi).2
  split
  · next h => rw [if_pos h.1]
  · split <;> first | exact hp | exact le_rfl

noncomputable def buy (t : ℕ → ℝ) (p : ℕ) (s : ℝ) (i : ℕ) :=
  if i = p ∧ 0 ≤ s ∧ (t i < 0 ∨ s ≤ t i) then s else t i

lemma buy_upper (t : ℕ → ℝ) {s : ℝ} (p : ℕ) (hs : 0 ≤ s) :
    0 ≤ buy t p s p ∧ buy t p s p ≤ s := by
  unfold buy
  split
  · exact ⟨hs,le_rfl⟩
  · next h =>
      push Not at h
      exact ⟨(h rfl hs).1, (h rfl hs).2.le⟩

lemma buy_old (t : ℕ → ℝ) (s : ℝ) (p i : ℕ) (h : 0 ≤ t i) :
    0 ≤ buy t p s i ∧ buy t p s i ≤ t i := by
  unfold buy
  split
  · next hs => exact ⟨hs.2.1,hs.2.2.resolve_left h.not_gt⟩
  · exact ⟨h,le_rfl⟩

lemma rent_buy (hm : multislope_menu n b l) (t : ℕ → ℝ) (p : ℕ) (s T : ℝ) :
    rent n l (buy t p s) T ≤ rent n l t T := by
  unfold rent
  apply add_le_add_right
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _
    (sub_nonneg.mpr (hm.2.2.2 i (i+1) (Nat.lt_succ_self _) (mem_range.mp hi)).2.le)
  unfold untilTime
  apply le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact until_le _ _ _ _
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨hj,hpos⟩ := mem_filter.mp hj
  have hbuy := buy_old t s p j hpos
  exact (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
    ⟨hj, hbuy.1⟩)))).trans hbuy.2

lemma buy_cost (hm : multislope_menu n b l) (t : ℕ → ℝ) (p : ℕ) (s T : ℝ)
    (hs : ¬ (0 ≤ s ∧ s ≤ T)) :
    multislope_schedule_cost n b l (buy t p s) T ≤ multislope_schedule_cost n b l t T := by
  unfold multislope_schedule_cost
  rw [add_assoc, add_assoc]
  refine add_le_add ?_ (rent_buy hm t p s T)
  apply sum_le_sum
  intro i hi
  have hp := price hm (mem_Icc.mp hi).2
  unfold buy
  split
  · split <;> first | exact hp | exact le_rfl
  · exact le_rfl

lemma buy_price (hm : multislope_menu n b l) (t : ℕ → ℝ) {p : ℕ} (hp : p ≤ n) (s : ℝ) :
    purchases n b (buy t p s) ≤ purchases n b t + b p := by
  have he : (∑ i ∈ Icc 1 n, if i = p then b i else 0) ≤ b p := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | exact price hm hp
  refine le_trans ?_ (add_le_add_right he _)
  unfold purchases
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : i = p
  · subst i
    have h1 : 0 ≤ if 0 ≤ t p then b p else 0 := by split <;> first | exact price hm hp | exact le_rfl
    rw [if_pos rfl]
    split
    · exact le_add_of_nonneg_left h1
    · exact add_nonneg h1 (price hm hp)
  · simp [buy, h]

-- At T the clock has either stayed below y or just reached it for the first time.
def Before (n : ℕ) (b l : ℕ → ℝ) (y T : ℝ) : Prop :=
  ∀ S, 0 ≤ S → S < T → multislope_offline_cost n b l S < y

def Reserve (n : ℕ) (b l t : ℕ → ℝ) (Q y : ℝ) : Prop :=
  ∀ T, 0 ≤ T → Before n b l y T → purchases n b t + rent n l t T ≤ Q

-- Buy p at the first crossing of y. Count the full purchase bill of the old schedule
-- and split rent at the crossing, keeping the earlier of repeated purchase times.
lemma augment (hm : multislope_menu n b l) (t : ℕ → ℝ) {p : ℕ} (hp : p ≤ n) {Q y : ℝ}
    (hQ : Reserve n b l t Q y) :
    ∃ t' : ℕ → ℝ, (∀ T, 0 ≤ T → multislope_offline_cost n b l T < y →
        multislope_schedule_cost n b l t' T ≤ multislope_schedule_cost n b l t T) ∧
      ∀ T, 0 ≤ T → purchases n b t' + rent n l t' T ≤ Q + (b p + l p * T) := by
  obtain ⟨s, hs⟩ := cut hm y
  refine ⟨buy t p s, fun T ht h => buy_cost hm t p s T (mt (hs T ht).mp h.not_ge), ?_⟩
  intro T hT
  have ex : ∃ S, 0 ≤ S ∧ Before n b l y S ∧
      (S = T ∨ (0 ≤ buy t p s p ∧ buy t p s p ≤ S)) := by
    by_cases h : y ≤ multislope_offline_cost n b l T
    · have hs0 := ((hs T hT).mpr h).1
      refine ⟨s, hs0, ?_, Or.inr (buy_upper t p hs0)⟩
      intro U hU hUs
      exact lt_of_not_ge fun hu => hUs.not_ge ((hs U hU).mpr hu).2
    · refine ⟨T, hT, ?_, Or.inl rfl⟩
      intro U _ hU
      exact (off_mono hm hU.le).trans_lt (lt_of_not_ge h)
  obtain ⟨S,hS,hb,hst⟩ := ex
  linarith only [hQ S hS hb, rent_buy hm t p s S, rent_step hm (buy t p s) hp hS hst,
    buy_price hm t hp s]

end SkiBridge

namespace SkiBridge
open Finset SkiClock Filter Topology

variable {n k : ℕ} {b l d : ℕ → ℝ}

def Chart (n : ℕ) (b l : ℕ → ℝ) (k : ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ i, i ≤ k → ∃ j, j ≤ n ∧ b j ≤ d i ∧ ∀ T, 0 ≤ T →
    (i = k ∨ multislope_offline_cost n b l T < d (i+1)) →
      b j + l j * T ≤ max (multislope_offline_cost n b l T) (d i)

-- A continuation F can extend any schedule with a reserve Q up to level y.
-- It preserves costs below y and charges at most D plus F after activation.
def plans (n : ℕ) (b l : ℕ → ℝ) (D : ℝ) : Set (ℝ → ℝ) :=
  {F | (∀ x, 0 ≤ F x) ∧ ∀ (t : ℕ → ℝ) (Q y : ℝ), y ≤ D → Reserve n b l t Q y →
    ∃ t' : ℕ → ℝ,
      (∀ T, 0 ≤ T → multislope_offline_cost n b l T < y →
        multislope_schedule_cost n b l t' T ≤ multislope_schedule_cost n b l t T) ∧
      ∀ T, 0 ≤ T → y ≤ multislope_offline_cost n b l T →
        multislope_schedule_cost n b l t' T ≤ Q + D + F (multislope_offline_cost n b l T)}

noncomputable def excess (D x : ℝ) := max 0 (x - D)

noncomputable def toll (D E u x : ℝ) :=
  min u (max 0 (x - D)) + if D + u ≤ x then E else 0

lemma terminal (hm : multislope_menu n b l) (hc : Chart n b l k d) :
    excess (d k) ∈ plans n b l (d k) := by
  obtain ⟨p,hp,_,hh⟩ := hc k le_rfl
  refine ⟨fun _ => le_max_left _ _, ?_⟩
  intro t Q y _ hQ
  obtain ⟨t',ht',hb⟩ := augment hm t hp hQ
  refine ⟨t',ht',?_⟩
  intro T hT _
  refine (cost_cap hm _ _).trans ((hb T hT).trans ?_)
  have hh' := hh T hT (Or.inl rfl)
  unfold excess
  have hmx : max (multislope_offline_cost n b l T) (d k) ≤
      d k + max 0 (multislope_offline_cost n b l T - d k) :=
    max_le (by linarith only [le_max_right (0:ℝ) (multislope_offline_cost n b l T - d k)])
      (le_add_of_nonneg_right (le_max_left _ _))
  linarith only [hh', hmx]

-- At a level where offline cost becomes flat, take the limit from earlier times.
-- This only bounds the line up to the first time the level is reached.
lemma line_bound {i p : ℕ} (hb : b p ≤ d i)
    (hh : ∀ T, 0 ≤ T → multislope_offline_cost n b l T < d (i+1) →
      b p + l p * T ≤ max (multislope_offline_cost n b l T) (d i))
    {u T : ℝ} (hu : 0 ≤ u) (hu' : u ≤ d (i+1) - d i) (hT : 0 ≤ T)
    (ha : Before n b l (d i + u) T) : b p + l p * T ≤ d i + u := by
  rcases hT.eq_or_lt with e|e
  · subst T
    simpa using hb.trans (le_add_of_nonneg_right hu)
  have hc : Continuous (fun t : ℝ => b p + l p * t) := by fun_prop
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Iio T) (x := T)).tendsto
  filter_upwards [(eventually_gt_nhds e).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht htT
  have hl := ha t ht.le htT
  exact (hh t ht.le (by linarith only [hl, hu'])).trans
    (max_le hl.le (le_add_of_nonneg_right hu))

lemma step_plan (hm : multislope_menu n b l) (hc : Chart n b l k d)
    {i j : ℕ} (hi : i < k) (hj : j ≤ k) (hij : d i < d j) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ d (i+1) - d i)
    {F : ℝ → ℝ} (hf : F ∈ plans n b l (d j)) (hnext : d (i+1) ≤ d j) :
    toll (d i) (d j) u + F ∈ plans n b l (d i) := by
  obtain ⟨p,hp,hb,hh⟩ := hc i hi.le
  have hdj : 0 ≤ d j := (price hm hp).trans (hb.trans hij.le)
  refine ⟨?_, ?_⟩
  · intro x
    simp only [Pi.add_apply, toll]
    have h : 0 ≤ if d i + u ≤ x then d j else 0 := by
      split <;> first | exact hdj | exact le_rfl
    exact add_nonneg (add_nonneg (le_min hu (le_max_left _ _)) h) (hf.1 x)
  intro t Q y hy hQ
  obtain ⟨t',ht',htb⟩ := augment hm t hp hQ
  have hQ' : Reserve n b l t' (Q + d i + u) (d i + u) := by
    intro T hT ha
    refine (htb T hT).trans ?_
    rw [add_assoc]
    exact add_le_add_right (line_bound hb (fun T hT h => hh T hT (Or.inr h)) hu hu' hT ha) _
  obtain ⟨t'',ht'',htc⟩ := hf.2 t' _ _ (by linarith only [hu',hnext]) hQ'
  refine ⟨t'', ?_, ?_⟩
  · intro T hT hx
    exact (ht'' T hT (by linarith only [hx,hy,hu])).trans (ht' T hT hx)
  intro T hT _
  simp only [Pi.add_apply, toll]
  let x := multislope_offline_cost n b l T
  rcases le_or_gt (d i + u) x with h|h
  · have hm' : u ≤ max 0 (x - d i) := le_max_of_le_right (by linarith only [h])
    rw [if_pos h, min_eq_left hm']
    linarith only [htc T hT h]
  · refine (ht'' T hT h).trans ((cost_cap hm _ _).trans ((htb T hT).trans ?_))
    have hh' := hh T hT (Or.inr (by change x < _; linarith only [h,hu']))
    have hm' : max 0 (x - d i) ≤ u := max_le hu (by linarith only [h])
    have hm'' : max x (d i) ≤ d i + max 0 (x - d i) :=
      max_le (by linarith only [le_max_right (0:ℝ) (x - d i)])
        (le_add_of_nonneg_right (le_max_left _ _))
    rw [if_neg h.not_ge, min_eq_right hm']
    linarith only [hh',hm'',hf.1 x]

lemma step_mix (hm : multislope_menu n b l) (hc : Chart n b l k d)
    {i j : ℕ} (hi : i < k) (hj : j ≤ k) (hij : d i < d j) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ d (i+1) - d i)
    {F : ℝ → ℝ} (hf : F ∈ convexHull ℝ (plans n b l (d j))) (hnext : d (i+1) ≤ d j) :
    toll (d i) (d j) u + F ∈ convexHull ℝ (plans n b l (d i)) := by
  obtain ⟨α, _, w, f, hw, hw1, hmem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hf
  refine mem_convexHull_of_exists_fintype w (fun a => toll (d i) (d j) u + f a) hw hw1
    (fun a => step_plan hm hc hi hj hij hu hu' (hmem a) hnext) ?_
  simp only [smul_add, sum_add_distrib, ← sum_smul, hw1, one_smul]

end SkiBridge

namespace SkiBridge
open Finset

lemma average {α : Type} {s : Finset α} {w : α → ℝ} {X : Set (ℝ → ℝ)} {f : α → ℝ → ℝ}
    (hne : X.Nonempty) (hc : Convex ℝ X) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hf : ∀ a ∈ s, f a ∈ X) :
    ∃ g ∈ X, ∀ x : ℝ, (∑ a ∈ s, w a) * g x = ∑ a ∈ s, w a * f a x := by
  have htot := sum_nonneg hw
  rcases htot.eq_or_lt with hz | hp
  · obtain ⟨g,hg⟩ := hne
    refine ⟨g,hg,fun x => ?_⟩
    rw [←hz, zero_mul]
    exact (sum_eq_zero (fun a ha => by rw [(sum_eq_zero_iff_of_nonneg hw).mp hz.symm a ha,
      zero_mul])).symm
  let M := ∑ a ∈ s, w a
  have hM : M ≠ 0 := hp.ne'
  have hs : (∑ a ∈ s, w a / M) = 1 := by
    rw [← sum_div]
    exact div_self hM
  refine ⟨_, hc.sum_mem (fun a ha => div_nonneg (hw a ha) hp.le) hs hf, ?_⟩
  intro x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change M * (w a / M * f a x) = w a * f a x
  field_simp

lemma triangular (k : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ i ∈ range k, ∑ j ∈ Ioc i k, g i j) =
    ∑ j ∈ range (k+1), ∑ i ∈ range j, g i j := by
  have hleft : ∀ i, Ioc i k = (range (k+1)).filter (i < ·) := by
    intro i
    ext j
    simp only [mem_Ioc,mem_filter,mem_range]
    omega
  have hright : ∀ j ∈ range (k+1), range j = (range k).filter (· < j) := by
    intro j hj
    replace hj := mem_range.mp hj
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp_rw [hleft,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [hright j hj,sum_filter]

lemma telescope {k K : ℕ} {w : ℕ → ℕ → Fin K → ℝ} (hk : 1 ≤ k)
    (hw : ∀ i, i < k → (∑ j ∈ Ioc i k, ∑ a, w i j a) =
      (if i = 0 then 1 else ∑ p ∈ range i, ∑ a, w p i a))
    (A : ℕ → ℝ) (hA : A k = 0) :
    (∑ i ∈ range k, (∑ j ∈ Ioc i k, ∑ a, w i j a) * A i) =
      A 0 + ∑ i ∈ range k, ∑ j ∈ Ioc i k, ∑ a, w i j a * A j := by
  rw [triangular k (fun i j => ∑ a, w i j a * A j), sum_range_succ]
  simp only [hA, mul_zero, sum_const_zero, add_zero]
  have h0 : (∑ i ∈ range k, if i = 0 then A i else 0) = A 0 := by
    rw [sum_ite_eq']
    simp [show 0 < k by omega]
  conv_rhs => lhs; rw [←h0]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hw i (mem_range.mp hi)]
  by_cases e : i = 0
  · subst i
    simp
  · simp [e,sum_mul]

end SkiBridge

namespace SkiBridge
open Finset SkiClock

variable {n k K : ℕ} {b l d : ℕ → ℝ} {w u : ℕ → ℕ → Fin K → ℝ}

def localEq (k : ℕ) (d : ℕ → ℝ) (w u : ℕ → ℕ → Fin K → ℝ)
    (G : ℕ → ℝ → ℝ) (i : ℕ) : Prop :=
  ∀ x : ℝ, (∑ j ∈ Ioc i k, ∑ a, w i j a) * G i x =
    ∑ j ∈ Ioc i k, ∑ a, w i j a * (toll (d i) (d j) (u i j a) x + G j x)

lemma monotone_step (hd : ∀ i j, i < j → j ≤ k → d i < d j)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) : d (i+1) ≤ d j := by
  rcases (show i+1 ≤ j from hij).eq_or_lt with e | e
  · exact (congrArg d e).le
  · exact (hd _ _ e hj).le

-- In a row of positive mass, average all continuations using the conditional outgoing weights.
-- For a zero row the jump to the terminal state at local time zero supplies a placeholder.
lemma recurse (hm : multislope_menu n b l) (hc : Chart n b l k d)
    (hd : ∀ i j, i < j → j ≤ k → d i < d j)
    (hw : ∀ i j, i < j → j ≤ k → ∀ a, 0 ≤ w i j a ∧ 0 ≤ u i j a ∧
      u i j a ≤ d (i+1) - d i) :
    ∃ G : ℕ → ℝ → ℝ, G k = excess (d k) ∧
      (∀ i, i ≤ k → G i ∈ convexHull ℝ (plans n b l (d i))) ∧
      ∀ i, i < k → localEq k d w u G i := by
  let P := fun r => ∃ G : ℕ → ℝ → ℝ, G k = excess (d k) ∧
      (∀ i, r ≤ i → i ≤ k → G i ∈ convexHull ℝ (plans n b l (d i))) ∧
      ∀ i, r ≤ i → i < k → localEq k d w u G i
  have hbase : P k := by
    refine ⟨fun _ => excess (d k),rfl,?_,by intros; omega⟩
    intro i h h'
    rw [le_antisymm h' h]
    exact subset_convexHull ℝ _ (terminal hm hc)
  have step : ∀ i, i < k → P (i+1) → P i := by
    rintro i hi ⟨G,hGk,hG,hE⟩
    let S := (Ioc i k) ×ˢ (univ : Finset (Fin K))
    let W := fun p : ℕ × Fin K => w i p.1 p.2
    let Z := fun p : ℕ × Fin K => toll (d i) (d p.1) (u i p.1 p.2) + G p.1
    let X := convexHull ℝ (plans n b l (d i))
    have hne : X.Nonempty := by
      refine ⟨_, step_mix hm hc hi le_rfl (hd _ _ hi le_rfl) (le_refl 0) ?_
        (hG k hi le_rfl) (monotone_step hd hi le_rfl)⟩
      exact sub_nonneg.mpr (hd i (i+1) (by omega) hi).le
    have hW : ∀ p ∈ S, 0 ≤ W p := by
      rintro ⟨j,a⟩ h
      obtain ⟨hij,hj⟩ := mem_Ioc.mp (mem_product.mp h).1
      exact (hw i j hij hj a).1
    have hZ : ∀ p ∈ S, Z p ∈ X := by
      rintro ⟨j,a⟩ h
      obtain ⟨hij,hj⟩ := mem_Ioc.mp (mem_product.mp h).1
      exact step_mix hm hc hi hj (hd _ _ hij hj) (hw i j hij hj a).2.1
        (hw i j hij hj a).2.2 (hG j hij hj) (monotone_step hd hij hj)
    obtain ⟨g,hg,he⟩ := average hne (convex_convexHull ℝ _) hW hZ
    let H := Function.update G i g
    have hHi : H i = g := Function.update_self _ _ _
    have hH : ∀ j, i < j → H j = G j := fun j h => Function.update_of_ne h.ne' _ _
    refine ⟨H, (hH k hi).trans hGk, ?_, ?_⟩
    · intro j hij hj
      rcases hij.eq_or_lt with e|e
      · subst j; rw [hHi]; exact hg
      · rw [hH j e]; exact hG j e hj
    · intro r hir hr x
      rcases hir.eq_or_lt with e|e
      · subst r
        rw [hHi]
        have hx := he x
        simp only [S, W, Z, sum_product, Pi.add_apply] at hx
        rw [hx]
        apply sum_congr rfl
        intro j hj
        rw [hH j (mem_Ioc.mp hj).1]
      · rw [hH r e, hE r e hr x]
        apply sum_congr rfl
        intro j hj
        rw [hH j (e.trans (mem_Ioc.mp hj).1)]
  obtain ⟨G,hg,ha,he⟩ := Nat.decreasingInduction (motive := fun r _ => P r) step hbase
    (Nat.zero_le k)
  exact ⟨G,hg,fun i => ha i (Nat.zero_le _), fun i => he i (Nat.zero_le _)⟩

-- Subtract the same terminal tail from every continuation. Conservation cancels all internal
-- values, leaving the expectation at the root and the edge bills.
lemma sum_local (hk : 1 ≤ k)
    (hw : ∀ i, i < k → (∑ j ∈ Ioc i k, ∑ a, w i j a) =
      (if i = 0 then 1 else ∑ p ∈ range i, ∑ a, w p i a))
    {G : ℕ → ℝ → ℝ} (hk' : G k = excess (d k))
    (he : ∀ i, i < k → localEq k d w u G i) (x : ℝ) :
    G 0 x = multislope_timed_bill k d w u x + excess (d k) x := by
  let A := fun i => G i x - excess (d k) x
  have hA : A k = 0 := by simp [A,hk']
  have hsum : (∑ i ∈ range k, (∑ j ∈ Ioc i k, ∑ a, w i j a) * A i) =
      multislope_timed_bill k d w u x +
        ∑ i ∈ range k, ∑ j ∈ Ioc i k, ∑ a, w i j a * A j := by
    unfold multislope_timed_bill
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp only [A]
    rw [mul_sub, he i (mem_range.mp hi) x]
    simp only [mul_sub, sum_mul, mul_add, sum_add_distrib, sum_sub_distrib, toll]
    ring
  rw [telescope hk hw A hA] at hsum
  have h := add_right_cancel hsum
  exact sub_eq_iff_eq_add.mp h

lemma toll_full {D E u x : ℝ} (h : D + u ≤ x) :
    toll D E u x = u + E := by
  have hm : u ≤ max 0 (x - D) := le_max_of_le_right (by linarith)
  simp only [toll, if_pos h, min_eq_left hm]

lemma bill_after (hd : ∀ i j, i < j → j ≤ k → d i < d j)
    (hw : ∀ i j, i < j → j ≤ k → ∀ a, 0 ≤ w i j a ∧ 0 ≤ u i j a ∧
      u i j a ≤ d (i+1) - d i) {x : ℝ} (hx : d k ≤ x) :
    multislope_timed_bill k d w u x = multislope_timed_bill k d w u (d k) := by
  unfold multislope_timed_bill
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro a _
  have hu := (hw i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2 a).2.2
  have h : d i + u i j a ≤ d k := by
    linarith only [hu,monotone_step hd (mem_range.mp hi) le_rfl]
  exact congrArg (w i j a * ·) ((toll_full (E := d j) (h.trans hx)).trans (toll_full h).symm)

end SkiBridge

namespace SkiBridge
open Finset SkiClock

variable {n k : ℕ} {b l d : ℕ → ℝ}

lemma empty (hm : multislope_menu n b l) : Reserve n b l (fun _ => -1) 0 0 := by
  intro T hT h
  have ht : T = 0 := by
    refine le_antisymm (le_of_not_gt fun h' => ?_) hT
    have hh := h (T / 2) (by linarith) (by linarith)
    exact hh.not_ge (off_pos hm (by linarith : 0 < T / 2)).le
  subst T
  have h0 : purchases n b (fun _ => -1) = 0 := by norm_num [purchases]
  rw [h0, zero_add]
  exact rent_le hm _ _

lemma realize (hm : multislope_menu n b l) (R : ℝ) {F : ℝ → ℝ}
    (hf : F ∈ convexHull ℝ (plans n b l 0)) (hle : ∀ x : ℝ, 0 < x → F x ≤ R * x) :
    multislope_random_bound n b l R := by
  obtain ⟨α, _, w, f, hw, hw1, hmem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hf
  choose t _ ht using fun a => (hmem a).2 _ 0 0 le_rfl (empty hm)
  let e := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, fun i => w (e i), fun i => t (e i), fun i => hw _, ?_, ?_⟩
  · exact (Equiv.sum_comp e w).trans hw1
  intro T hT
  rw [Equiv.sum_comp e (fun a => w a * multislope_schedule_cost n b l (t a) T)]
  refine le_trans ?_ (hle _ (off_pos hm hT))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (by simpa using ht a T hT.le (off_pos hm hT).le) (hw a)

lemma transfer (hm : multislope_menu n b l) {R : ℝ} (hR : 1 < R) (hk : 1 ≤ k)
    (hd0 : d 0 = 0) (hd : ∀ i j, i < j → j ≤ k → d i < d j)
    (hc : Chart n b l k d) (h : multislope_timed_flow k d R 0) :
    multislope_random_bound n b l R := by
  obtain ⟨K,w,u,hw,he,hbill⟩ := h
  obtain ⟨G,hGk,hG,hE⟩ := recurse hm hc hd hw
  have h0 := hG 0 (Nat.zero_le k)
  rw [hd0] at h0
  apply realize hm R h0
  intro x hx
  rw [sum_local hk he hGk hE x, excess]
  rcases le_total x (d k) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simpa using hbill x hx.le h
  · have hp : 0 < d k := hd0.symm.trans_lt (hd 0 k hk le_rfl)
    rw [bill_after hd hw h, max_eq_right (sub_nonneg.mpr h)]
    linarith only [hbill (d k) hp.le le_rfl, mul_nonneg (sub_nonneg.mpr hR.le) (sub_nonneg.mpr h)]

end SkiBridge

theorem multislope_timed_menu (m : ℕ) (hm : 1 ≤ m) (b l : ℕ → ℝ) (hb : multislope_menu m b l)
    (R : ℝ) (hR : 1 < R)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ d : ℕ → ℝ, d 0 = 0 →
      (∀ i j, i < j → j ≤ k → d i < d j) → multislope_timed_flow k d R 0) :
    multislope_random_bound m b l R := by
  obtain ⟨k, hk1, hkm, d, hd0, hd, hc⟩ := multislope_menu_entry_levels hm hb
  exact SkiBridge.transfer hb hR hk1 hd0 hd hc (h k hk1 hkm d hd0 hd)
