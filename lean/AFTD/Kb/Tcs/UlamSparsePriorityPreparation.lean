import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth
import AFTD.Kb.Tcs.UlamMarkedScoreBound
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamCellJumpCharge

/-!
# ulam_sparse_priority_preparation

Topic: combinatorics   Node: b77e28cd41bf

Provenance: helper lemma. IN-3959. Toward ulam_three_regular_slices and ulam_three_bounded_cover for OP-4544. Finite product proof in state/campaigns/ulam_anticode_conjecture/resampling.md, replacing the argument of sweep.md. Uses ulam_trace_fourth (including its private conditional moment argument for the score cap), ulam_cell_smoothing and ulam_cell_jump_charge. Compare global hypercontractivity in arXiv:2307.01356.

Let F be a nonempty finite ensemble of [0,1] functions on the same uniform finite product. Use the scores, marks and walk of ulam_marked_score_bound with fixed degree r, step b and length n. Suppose s∈[0,1], w,u>0, v≥0 bounds k s^(2k) for every k>r. Take disjoint bands (l_i,e_i] with 0<e_i≤u, 0<t_i≤1 and 0≤2^r l_i≤t_i² e_i. For each function, coordinate and i assume 2^r times its degree-through-r influence is at most t_i² e_i. Require 4^r≤u z times the number of bands. A single band i then gives every section the stated load bounds t_i² and total expected mark count at most 2^r/e_i. Its walk followed by smoothing with retention s preserves each mean and the unit interval. The absolute change from integrating any one coordinate out is bounded by a common [0,1] cost per section and input, with ensemble and input average at most UFilter.ceilingCost r n b t_i u z w v.
-/

set_option maxHeartbeats 1600000
namespace UFilter
open UFans UPulse Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

variable {r : ℕ} {f g : (ι → A) → ℝ} {b l e u t : ℝ}


def swing (g : (ι → A) → ℝ) (i : ι) : (ι → A) → ℝ :=
  jump g (univ.erase i) i

lemma swing_eq (g : (ι → A) → ℝ) (i : ι) (x : ι → A) :
    swing g i x = g x - 𝔼 a, g (Function.update x i a) := by
  have c : insert i (univ.erase i) = univ := insert_erase (mem_univ _)
  have p (y : ι → A) : pin univ g y = g y := by
    have m (z : ι → A) : mix univ y z = y := by funext j; simp [mix]
    simp [pin,m]
  have h := pin_update (notMem_erase i univ) g x
  simp only [c, p] at h
  simp only [swing,jump,c,p,h]

lemma swing_en (g : (ι → A) → ℝ) (i : ι) (S : Finset ι) :
    en (swing g i) S = if i ∈ S then en g S else 0 := by
  have he : (S ⊆ insert i (univ.erase i) ∧ ¬ S ⊆ univ.erase i) ↔ i ∈ S := by
    rw [insert_erase (mem_univ _)]
    refine ⟨fun k => ?_, fun ki => ⟨subset_univ _, fun h => notMem_erase i univ (h ki)⟩⟩
    by_contra hn
    exact k.2 fun j hj => mem_erase.mpr ⟨by rintro rfl; exact hn hj, mem_univ _⟩
  simp only [en, swing, sp_jump_formula, he]
  by_cases hi : i ∈ S <;> simp [hi]

lemma swing_tail {s v : ℝ} (r : ℕ) (hv : 0 ≤ v)
    (hv' : ∀ j : ℕ, r < j → (j:ℝ) * (s^2)^j ≤ v)
    (g : (ι → A) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (∑ i : ι, 𝔼 x, (swing (smooth s g) i x - Low r (swing (smooth s g) i) x)^2) ≤ v := by
  let D := (univ : Finset (Finset ι)).filter (fun T => ¬ T.card ≤ r)
  have aux : (∑ T ∈ D, en g T) ≤ 1 := by
    calc
      _ ≤ ∑ T, en g T :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          expect_nonneg fun _ _ => sq_nonneg _
      _ = 𝔼 x, g x ^ 2 := UFans.parseval g
      _ ≤ 1 := expect_le univ_nonempty fun x _ => pow_le_one₀ (hg x).1 (hg x).2
  simp only [sp_tail_eq, swing_en]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_of_le_one_right hv aux)
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  rw [← sum_filter, show univ.filter (fun i => i ∈ T) = T by ext; simp,
      sum_const,nsmul_eq_mul,sp_en_smooth,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv' T.card (Nat.lt_of_not_ge (mem_filter.mp hT).2))
    (expect_nonneg fun _ _ => sq_nonneg _)

lemma control_change (w x y : ℝ) (hw : 0 < w) (hx : |x| ≤ 1) :
    |x| ≤ 2*w + y^4 / w^4 + (x-y)^2 / w^2 := by
  by_cases h : |y| ≤ w
  · by_cases ht : |x-y| ≤ w
    · linarith only [abs_sub_abs_le_abs_sub x y, h, ht, show 0 ≤ y^4/w^4 by positivity,
        show 0 ≤ (x-y)^2/w^2 by positivity]
    have hq : 1 ≤ (x-y)^2/w^2 := by
      rw [one_le_div (by positivity : 0 < w^2), ← sq_abs (x-y)]
      exact pow_le_pow_left₀ hw.le (le_of_not_ge ht) _
    exact hx.trans (hq.trans (le_add_of_nonneg_left (by positivity)))
  have hq : 1 ≤ y^4/w^4 := by
    rw [one_le_div (by positivity : 0 < w^4)]
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ hw.le (le_of_not_ge h) 4
  exact hx.trans (hq.trans ((le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))))

def costAt (r : ℕ) (s w : ℝ) (g : (ι → A) → ℝ) (x : ι → A) :=
  min 1 (2*w + (∑ i, (Low r (swing (smooth s g) i) x)^4) / w^4 +
    (∑ i, (swing (smooth s g) i x - Low r (swing (smooth s g) i) x)^2) / w^2)

lemma costAt_spec {s w : ℝ} (r : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1) (hw : 0 < w)
    (g : (ι → A) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (x : ι → A) :
    (0 ≤ costAt r s w g x ∧ costAt r s w g x ≤ 1) ∧
    ∀ i, |smooth s g x - 𝔼 a, smooth s g (Function.update x i a)| ≤ costAt r s w g x := by
  refine ⟨⟨?_, min_le_left _ _⟩, ?_⟩
  · unfold costAt
    positivity
  intro i
  rw [← swing_eq]
  have j : |swing (smooth s g) i x| ≤ 1 := jump_bound (smooth_range hs hs' hg) _ _ _
  refine le_min j ((control_change w _ (Low r (swing (smooth s g) i) x) hw j).trans ?_)
  refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
    (div_le_div_of_nonneg_right ?_ (by positivity))
  · exact single_le_sum (f := fun j => (Low r (swing (smooth s g) j) x)^4)
      (fun _ _ => by positivity) (mem_univ i)
  exact single_le_sum (f := fun j => (swing (smooth s g) j x - Low r (swing (smooth s g) j) x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

lemma costAt_mean {s w v : ℝ} (r : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hv : 0 ≤ v) (hv' : ∀ j : ℕ, r < j → (j:ℝ) * (s^2)^j ≤ v)
    (g : (ι → A) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (𝔼 x, costAt r s w g x) ≤ 2*w + (r:ℝ)*144^r*mass r g/w^4 + v/w^2 := by
  unfold costAt
  refine (expect_le_expect fun _ _ => min_le_right _ _).trans ?_
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← expect_div,← expect_div,
    expect_sum_comm,expect_sum_comm]
  exact add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (ulam_priority_derivative_fourth r g hs hs') (by positivity)))
    (div_le_div_of_nonneg_right (swing_tail r hv hv' g hg) (sq_nonneg w))


variable {Ω β : Type} [Fintype Ω] [Nonempty Ω] [Fintype β] [Nonempty β]

lemma band_select (r : ℕ) (F : Ω → (ι → A) → ℝ)
    (hf : ∀ o x, 0 ≤ F o x ∧ F o x ≤ 1)
    {l e : β → ℝ} {u z : ℝ} (hu : 0 < u) (he : ∀ i, e i ≤ u)
    (hd : ∀ i j, i ≠ j → e i ≤ l j ∨ e j ≤ l i)
    (hz : 4^r ≤ u * Fintype.card β * z) :
    ∃ i, (𝔼 o, gap r (F o) (l i) (e i) u) ≤ z := by
  have bound (o : Ω) : u * (∑ i, gap r (F o) (l i) (e i) u) ≤ 4^r := by
    refine (gap_sum r (F o) hu he hd).trans ?_
    calc
      _ ≤ (2:ℝ)^r*2^r := mul_le_mul_of_nonneg_left (total_bound r (hf o)) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have q : u * (∑ i, 𝔼 o, gap r (F o) (l i) (e i) u) ≤ 4^r := by
    rw [← expect_sum_comm, mul_expect]
    exact expect_le univ_nonempty fun o _ => bound o
  have p : (∑ i, 𝔼 o, gap r (F o) (l i) (e i) u) ≤ ∑ _i : β, z := by
    apply le_of_mul_le_mul_left _ hu
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    exact q.trans hz
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty p
  exact ⟨i,hi⟩

def ceilingMass (r n : ℕ) (b t u z : ℝ) :=
  2*(u + (1-b)^(2*n) * 4^r) * 2^r +
  2*(4^r)^2 * z + 2*4^r * (2^r * (((n:ℝ)*b*t)^2 * price r r))

def ceilingCost (r n : ℕ) (b t u z w v : ℝ) :=
  2*w + (r:ℝ)*144^r * ceilingMass r n b t u z / w^4 + v/w^2

lemma averaged_cost {s w v z : ℝ} (F : Ω → (ι → A) → ℝ)
    (hf : ∀ o x, 0 ≤ F o x ∧ F o x ≤ 1)
    (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hv : 0 ≤ v) (hv' : ∀ j : ℕ, r < j → (j:ℝ) * (s^2)^j ≤ v)
    (hl : ∀ o, Load (active ι r) (mark r (F o) l e) r (t^2))
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : 2*b*(active ι r).card ≤ 1) (n : ℕ)
    (hz : (𝔼 o, gap r (F o) l e u) ≤ z) :
    (𝔼 o, 𝔼 x, costAt r s w (walk (active ι r) (mark r (F o) l e) b (F o) n) x)
      ≤ ceilingCost r n b t u z w v := by
  let G (o : Ω) := walk (active ι r) (mark r (F o) l e) b (F o) n
  have a : (𝔼 o, mass r (G o)) ≤ ceilingMass r n b t u z := by
    have h := Finset.expect_le_expect (s := univ) fun o _ =>
      ulam_marked_score_bound (hf o) hu (hl o) ht ht' hb hb' n
    simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h
    exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz
      (by positivity))) le_rfl)
  have h := Finset.expect_le_expect (s := univ) fun o _ =>
    costAt_mean (w := w) r hs hs' hv hv' (G o) (walk_range (mark_local _ _ _ _) hb hb' (hf o) n)
  simp only [expect_add_distrib, Fintype.expect_const, ← expect_div, ← mul_expect] at h
  exact h.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity))) le_rfl)


end
end UFilter

open scoped BigOperators

theorem ulam_sparse_priority_preparation
    {ι A Ω β : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [Fintype Ω] [Nonempty Ω] [Fintype β] [Nonempty β]
    (r n : ℕ) (F : Ω → (ι → A) → ℝ) (hf : ∀ o x, 0 ≤ F o x ∧ F o x ≤ 1)
    {b s u v w z : ℝ} {l e t : β → ℝ}
    (hb : 0 ≤ b) (hb' : 2*b*(UFilter.active ι r).card ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : 0 < u) (hw : 0 < w)
    (hv : 0 ≤ v) (hv' : ∀ k : ℕ, r < k → (k:ℝ) * (s^2)^k ≤ v)
    (hz : 4^r ≤ u * Fintype.card β * z)
    (he : ∀ i, 0 < e i ∧ e i ≤ u) (ht : ∀ i, 0 < t i ∧ t i ≤ 1)
    (hl : ∀ i, 0 ≤ l i ∧ 2^r*l i ≤ (t i)^2*e i)
    (hd : ∀ i j, i ≠ j → e i ≤ l j ∨ e j ≤ l i)
    (hinf : ∀ o i a, 2^r*UPulse.infLow r (F o) a ≤ (t i)^2*e i) :
    ∃ i : β, let B := UFilter.active ι r
             let c := fun o => UFilter.mark r (F o) (l i) (e i)
             let G := fun o => UFilter.walk B (c o) b (F o) n
             let H := fun o => UPulse.smooth s (G o)
             (∀ o, UFilter.Local B (c o) ∧ UFilter.Load B (c o) r (t i ^ 2) ∧
               e i * (∑ T ∈ B, 𝔼 x, c o T x) ≤ 2^r ∧
               (𝔼 x, H o x) = (𝔼 x, F o x) ∧ ∀ x, 0 ≤ H o x ∧ H o x ≤ 1) ∧
             ∃ m : Ω → (ι → A) → ℝ, (∀ o x, 0 ≤ m o x ∧ m o x ≤ 1) ∧
               (∀ o x j, |H o x - 𝔼 a, H o (Function.update x j a)| ≤ m o x) ∧
               (𝔼 o, 𝔼 x, m o x) ≤ UFilter.ceilingCost r n b (t i) u z w v := by
  obtain ⟨i,hi⟩ := UFilter.band_select r F hf hu (fun j => (he j).2) hd hz
  let B := UFilter.active ι r
  let c := fun o => UFilter.mark r (F o) (l i) (e i)
  let G := fun o => UFilter.walk B (c o) b (F o) n
  have load (o) := UFilter.mark_load r (F o) (hl i).1 (he i).1 (sq_nonneg (t i))
    (hl i).2 (hinf o i)
  have hG (o) : ∀ x, 0 ≤ G o x ∧ G o x ≤ 1 :=
    UFilter.walk_range (load o).1 hb hb' (hf o) n
  refine ⟨i, ?_, (fun o => UFilter.costAt r s w (G o)), ?_, ?_, ?_⟩
  · intro o
    refine ⟨(load o).1,(load o).2.1, (load o).2.2.trans ?_, ?_,
      UPulse.smooth_range hs hs' (hG o)⟩
    · exact mul_le_of_le_one_right (by positivity)
        (Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (hf o x).1 (hf o x).2)
    exact (UPulse.smooth_mean s (G o)).trans (UFilter.walk_mean _ _ _ _ _)
  · exact fun o x => (UFilter.costAt_spec r hs hs' hw _ (hG o) x).1
  · exact fun o x => (UFilter.costAt_spec r hs hs' hw _ (hG o) x).2
  exact UFilter.averaged_cost F hf hu.le hs hs' hv hv' (fun o => (load o).2.1)
    (ht i).1 (ht i).2 hb hb' n hi
