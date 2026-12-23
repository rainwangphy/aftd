import AFTD.Prelude

/-!
# condorcet_rank_cutoff_contraction

Topic: social_choice   Node: 5f46ee19970b

Provenance: helper lemma. OP-4157, IN-2610. New estimates for the local rule approach to the election problem at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/forced_ranks.md and nested_anchors.md.

For a shifted cutoff gate on n ranks with fallback no higher than the cutoff, make the same random choice for two different input ranks i and j. Charge an output disagreement by one plus a to the power of the larger output rank. Assume the copying probability fits each output bin when the input is the largest of four independent uniform ranks. If the other three have maximum below j with mass at most the independent probability, the expected charge multiplied by four and by one minus four a is at most one minus a times the original charge. Here 0 < a ≤ 1/4 and n times a squared is at least twelve.
-/

open Finset
set_option maxHeartbeats 1800000
noncomputable section
namespace CutoffMotion

variable {Ω : Type} [Fintype Ω]

def cost (a : ℝ) (j : ℕ) := (1+a)^j
def gap (a : ℝ) (x y : ℕ) := if x=y then (0:ℝ) else cost a (max x y)
def move (t l k : ℕ) := if k<t then k+1 else l
def mass (w : Ω → ℝ) (t : Ω → ℕ) (j : ℕ) :=
  ∑ e, if j<t e then w e else 0
def cap (a : ℝ) (w : Ω → ℝ) (t : Ω → ℕ) (j : ℕ) :=
  ∑ e, w e * cost a (min (t e) (j+1))

lemma c_mono {a : ℝ} (ha : 0 < a) {i j : ℕ} (ij : i ≤ j) : cost a i ≤ cost a j :=
  pow_le_pow_right₀ (by linarith : 1 ≤ 1+a) ij

lemma cap_succ (a : ℝ) (w : Ω → ℝ) (t : Ω → ℕ) (j : ℕ) :
    cap a w t (j+1) = cap a w t j + mass w t (j+1) * (a * cost a (j+1)) := by
  rw [cap,cap,mass,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : j+1<t e
  · rw [if_pos h, min_eq_right h, min_eq_right h.le]
    unfold cost
    rw [pow_succ _ (j+1)]
    ring
  rw [if_neg h,min_eq_left (by omega : t e ≤ j+1+1),min_eq_left (le_of_not_gt h)]
  ring

lemma cap_bound (n : ℕ) (a : ℝ) (w : Ω → ℝ) (t : Ω → ℕ) (z : ℕ → ℝ)
    (hw : ∀ e, 0 ≤ w e) (total : (∑ e, w e) ≤ 1)
    (ha : 0 < a) (hs : 3*a ≤ 1)
    (start : z 0=1) (smooth : ∀ i, i+1<n → z (i+1) ≤ (1+a^2)*z i)
    (room : ∀ i<n, z i*mass w t i ≤ 1)
    (j : ℕ) (hj : j<n) : z j * cap a w t j ≤ (1+3*a)*cost a j := by
  induction j with
  | zero =>
    rw [start,one_mul]
    calc
      _ ≤ ∑ e, w e * cost a 1 := sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (c_mono ha (min_le_right _ _)) (hw e)
      _ = (∑ e, w e) * cost a 1 := (sum_mul _ _ _).symm
      _ ≤ 1 * cost a 1 := mul_le_mul_of_nonneg_right total (by unfold cost; positivity)
      _ ≤ (1+3*a)*cost a 0 := by simp [cost]; linarith
  | succ j ih =>
    have b : 0 ≤ cap a w t j := by
      unfold cap cost
      exact sum_nonneg fun e _ => mul_nonneg (hw e) (by positivity)
    have v : z (j+1)*cap a w t j ≤ (1+a^2)*((1+3*a)*cost a j) := by
      apply (mul_le_mul_of_nonneg_right (smooth j hj) b).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
    have s := mul_le_mul_of_nonneg_right (room (j+1) hj)
      (show 0 ≤ a * cost a (j+1) by unfold cost; positivity)
    have g : 0 ≤ a^2*(1-3*a)*cost a j :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)) (by unfold cost; positivity)
    rw [cap_succ]
    have step : cost a (j+1) = cost a j*(1+a) := pow_succ _ _
    rw [step] at s ⊢
    linarith only [v,s,g]

lemma coupling (a : ℝ) (ha : 0 < a) (w : Ω → ℝ) (t l : Ω → ℕ)
    (hw : ∀ e, 0 ≤ w e) (low : ∀ e, l e ≤ t e)
    (i j : ℕ) (ij : i ≤ j) :
    (∑ e, w e * gap a (move (t e) (l e) i) (move (t e) (l e) j)) ≤ cap a w t j := by
  apply sum_le_sum
  intro e _
  refine mul_le_mul_of_nonneg_left ?_ (hw e)
  unfold gap
  split
  · unfold cost
    positivity
  apply c_mono ha
  have b := low e
  unfold move
  split_ifs <;> omega

lemma dropped (a : ℝ) (ha : 0 < a) (hs : 4*a ≤ 1)
    (n : ℕ) (w : Ω → ℝ) (t l : Ω → ℕ) (z : ℕ → ℝ)
    (hw : ∀ e, 0 ≤ w e) (total : (∑ e, w e) ≤ 1)
    (low : ∀ e, l e ≤ t e)
    (start : z 0=1) (smooth : ∀ i, i+1<n → z (i+1) ≤ (1+a^2)*z i)
    (room : ∀ i<n, z i*mass w t i ≤ 1)
    (i j : ℕ) (ij : i ≤ j) (hj : j<n) (zj : 0 ≤ z j) :
    (1-4*a)*z j * (∑ e, w e * gap a (move (t e) (l e) i) (move (t e) (l e) j)) ≤
      (1-a)*cost a j := by
  rw [mul_assoc]
  have L := (mul_le_mul_of_nonneg_left (coupling a ha w t l hw low i j ij) zj).trans
    (cap_bound n a w t z hw total ha (by linarith) start smooth room j hj)
  refine (mul_le_mul_of_nonneg_left L (sub_nonneg.mpr hs)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) (by unfold cost; positivity)

end CutoffMotion
end

open CutoffMotion
noncomputable section
namespace CutoffMotion

def load3 (n i : ℕ) := max (1:ℝ) (4*(i:ℝ)^3/(n:ℝ)^3)

lemma rise (n : ℕ) (a : ℝ) (big : 12 ≤ a^2 * n) (i : ℕ) (hi : i+1<n) :
    load3 n (i+1) ≤ (1+a^2)*load3 n i := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi.le
  have m : (1:ℝ) ≤ load3 n i := le_max_left _ _
  have r : load3 n i + a^2 ≤ (1+a^2)*load3 n i := by
    linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg a)]
  refine le_trans (max_le (by linarith [sq_nonneg a]) ?_) r
  have p : ((i:ℝ)+1)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by positivity) h 2
  have D : 4*((i:ℝ)+1)^3 - 4*(i:ℝ)^3 ≤ 12*(n:ℝ)^2 := by
    linarith only [p, Nat.cast_nonneg (α:=ℝ) i]
  have e : 4*((i:ℝ)+1)^3/(n:ℝ)^3 - 4*(i:ℝ)^3/(n:ℝ)^3 ≤ a^2 := by
    rw [←sub_div, div_le_iff₀ (by positivity)]
    linarith only [D,mul_le_mul_of_nonneg_right big (sq_nonneg (n:ℝ))]
  rw [Nat.cast_succ]
  exact (sub_le_iff_le_add'.mp e).trans (add_le_add_left (le_max_right _ _) _)

lemma capacity (n i : ℕ) (hn : 0<n) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hc : b * (((i:ℝ)+1)^4-(i:ℝ)^4) ≤ (n:ℝ)^3) : load3 n i * b ≤ 1 := by
  unfold load3
  rw [max_mul_of_nonneg _ _ hb,one_mul]
  refine max_le hu ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have d : 4*(i:ℝ)^3 ≤ ((i:ℝ)+1)^4-(i:ℝ)^4 := by
    linarith only [sq_nonneg (i:ℝ), Nat.cast_nonneg (α:=ℝ) i]
  linarith only [hc,mul_le_mul_of_nonneg_left d hb]

end CutoffMotion
end

theorem condorcet_rank_cutoff_contraction {Ω : Type} [Fintype Ω]
    (n : ℕ) (a : ℝ) (w : Ω → ℝ) (t l : Ω → ℕ)
    (ha : 0<a) (hs : 4*a ≤ 1) (big : 12 ≤ a^2 * n)
    (hw : ∀ e, 0 ≤ w e) (ht : (∑ e, w e) = 1)
    (low : ∀ e, l e ≤ t e)
    (room : ∀ k<n, (∑ e, if k<t e then w e else 0) *
        (((k:ℝ)+1)^4-(k:ℝ)^4) ≤ (n:ℝ)^3)
    (i j : ℕ) (ij : i<j) (hj : j<n)
    (v : ℕ → ℝ) (hv : ∀ k<n, 0 ≤ v k)
    (others : (∑ k ∈ Finset.range j, v k) ≤ (j:ℝ)^3/(n:ℝ)^3) :
    let score := fun e m => if m<t e then m+1 else l e
    let dist := fun x y : ℕ => if x=y then (0:ℝ) else (1+a)^max x y
    4*(1-4*a)*(∑ k ∈ Finset.range n, v k *
      ∑ e, w e * dist (score e (max i k)) (score e (max j k))) ≤ (1-a)*(1+a)^j := by
  intro score dist
  have hn : 0<n := by omega
  have bound (s : ℕ) (e : s<n) : load3 n s * mass w t s ≤ 1 := by
    apply capacity n s hn _ _ _ (room s e)
    · apply sum_nonneg
      intro y _
      split
      · exact hw _
      exact le_rfl
    · apply le_trans _ ht.le
      refine sum_le_sum fun y _ => ?_
      split
      · exact le_rfl
      exact hw _
  have start : load3 n 0 = 1 := by simp [load3]
  have B := cap_bound n a w t (load3 n) hw ht.le ha (by linarith)
    start (rise n a big) bound j hj
  have hcap : 0 ≤ cap a w t j := by
    unfold cap cost
    exact sum_nonneg fun e _ => mul_nonneg (hw e) (by positivity)
  let H := fun k => ∑ e, w e * dist (score e (max i k)) (score e (max j k))
  have compare : (∑ k ∈ range n, v k * H k) ≤ (∑ k ∈ range j, v k) * cap a w t j := by
    have trunc : (∑ k ∈ range j, v k * H k) = ∑ k ∈ range n, v k * H k := by
      refine sum_subset (range_mono hj.le) ?_
      intro k _ hk
      have h : j ≤ k := le_of_not_gt (fun c => hk (mem_range.mpr c))
      simp [H, max_eq_right (ij.le.trans h), max_eq_right h, dist]
    rw [←trunc,sum_mul]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hv k ((mem_range.mp hk).trans hj))
    have h : k ≤ j := (mem_range.mp hk).le
    unfold H
    rw [max_eq_left h]
    exact coupling a ha w t l hw low (max i k) j (max_le ij.le h)
  have L : 4 * (∑ k ∈ range n, v k * H k) ≤ (1+3*a)*cost a j := by
    refine le_trans (mul_le_mul_of_nonneg_left compare (by norm_num)) (le_trans ?_ B)
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hcap
    refine le_trans (mul_le_mul_of_nonneg_left others (by norm_num)) ?_
    rw [←mul_div_assoc]
    exact le_max_right _ _
  rw [mul_comm (4:ℝ),mul_assoc]
  refine (mul_le_mul_of_nonneg_left L (sub_nonneg.mpr hs)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) (by unfold cost; positivity)
