import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementKernel
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution

/-!
# condorcet_clock_retirement_continuous

Topic: social_choice   Node: c6e218f70f06

Provenance: helper lemma. OP-4157, IN-2737. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_moving.md, experiment 77871.

For three ordered deterministic private retirement indices and any common retirement index, the discrete prefix cost exceeds the polynomial in the four geometric durations by at most 77 times the tick size. Retirement after observation is clipped to the observation date. The denominator is at least one half and the multiplier has absolute value at most two.
-/

namespace ClockExit
open Finset ClockPrivate
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def continuous (i : ℕ) (s : ℝ) := (1-(1-s)^i)/(i:ℝ)
def cprim (Y γ t : ℝ) (i : ℕ) (s : ℝ) :=
  (i:ℝ)/(i+1:ℝ)*continuous i s -
  γ*continuous (i+1) (min s t) +
  (1-t)*(1/Y/(i+1:ℝ)-γ)*(continuous i s-continuous i (min s t))
def kernel (Y γ t a b c Z : ℝ) :=
  let f := cprim Y γ t
  f 3 a + (1-a)*(f 2 b-f 2 a) +
    (1-a)*(1-b)*(f 1 c-f 1 b) +
    (1-a)*(1-b)*(1-c)*(f 0 Z-f 0 c)

lemma scale_diff {h : ℝ} (hp : 0 < h) (hs : h < 1) (i : ℕ) (hi : i ≠ 0) :
    0 ≤ h/(1-(1-h)^i)-1/(i:ℝ) ∧ h/(1-(1-h)^i)-1/(i:ℝ) ≤ h := by
  have p : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have r := sub_pos.mpr hs
  have d := sub_pos.mpr (pow_lt_one₀ r.le (show 1-h < 1 by linarith) hi)
  have l := one_add_mul_le_pow (show -2 ≤ -h by linarith) i
  have u := one_add_mul_le_pow (show -2 ≤ h by linarith) i
  have t : (1+h)*(1-h) ≤ 1 := by nlinarith [sq_nonneg h]
  have t1 := pow_le_one₀ (mul_nonneg (by linarith) r.le) t (n:=i)
  rw [mul_pow] at t1
  have q := (mul_le_mul_of_nonneg_right u (pow_nonneg r.le i)).trans t1
  rw [← sub_eq_add_neg] at l
  constructor
  · rw [sub_nonneg,div_le_div_iff₀ p d]
    linarith only [l]
  · rw [sub_le_iff_le_add,div_le_iff₀ d]
    apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc,mul_add,mul_one_div,div_self p.ne']
    linarith only [q]

lemma geom_diff {h : ℝ} (hp : 0 < h) (hs : h < 1) (i n : ℕ) :
    |geom h i n-continuous i (1-(1-h)^n)| ≤ h := by
  by_cases hi : i = 0
  · simpa [hi,geom,continuous] using hp.le
  have r := sub_pos.mpr hs
  have a : (1-h)^n ≤ 1 := pow_le_one₀ r.le (by linarith)
  have l := sub_nonneg.mpr (pow_le_one₀ (pow_nonneg r.le n) a (n:=i))
  have u : 1-((1-h)^n)^i ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨x,y⟩ := scale_diff hp hs i hi
  rw [geom,continuous,sub_sub_cancel,div_eq_mul_one_div (1-((1-h)^n)^i),← mul_sub,
    abs_of_nonneg (mul_nonneg l x)]
  exact (mul_le_of_le_one_left x u).trans y

lemma primitive_diff {h Y γ : ℝ} (hp : 0 < h) (hs : h < 1)
    (yl : 1/2 ≤ Y) (gl : |γ| ≤ 2) (d i n : ℕ) :
    |primitive h Y γ d i n - cprim Y γ (1-(1-h)^d) i (1-(1-h)^n)| ≤ 11*h := by
  have r := sub_pos.mpr hs
  have t : min (1-(1-h)^n) (1-(1-h)^d) = 1-(1-h)^min n d := by
    rcases le_total n d with nd|nd
    · rw [min_eq_left nd,min_eq_left (sub_le_sub_left
        (pow_le_pow_of_le_one r.le (by linarith) nd) 1)]
    · rw [min_eq_right nd,min_eq_right (sub_le_sub_left
        (pow_le_pow_of_le_one r.le (by linarith) nd) 1)]
  let e (j m : ℕ) := geom h j m-continuous j (1-(1-h)^m)
  let A := (i:ℝ)/(i+1:ℝ)
  let D := (1-h)^d*(1/Y/(i+1:ℝ)-γ)
  have up : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have ah : |A| ≤ 1 := by
    unfold A
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith
  have y : 0 < Y := by linarith
  have dl : |1/Y/(i+1:ℝ)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),div_le_iff₀ y]
    nlinarith only [yl,mul_nonneg up y.le]
  have du : |D| ≤ 4 := by
    unfold D
    rw [abs_mul,abs_of_nonneg (pow_nonneg r.le _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ r.le (by linarith))).trans
    linarith only [abs_sub (1/Y/(i+1:ℝ)) γ,gl,dl]
  have bl : |e i n - e i (min n d)| ≤ 2*h :=
    (abs_sub _ _).trans (by
      unfold e
      linarith only [geom_diff hp hs i n,geom_diff hp hs i (min n d)])
  unfold primitive cprim
  rw [t,sub_sub_cancel]
  have eq : (i:ℝ)/(i+1:ℝ)*geom h i n - γ*geom h (i+1) (min n d) +
        (1-h)^d*(1/Y/(i+1:ℝ)-γ)*(geom h i n-geom h i (min n d)) -
      ((i:ℝ)/(i+1:ℝ)*continuous i (1-(1-h)^n) - γ*continuous (i+1) (1-(1-h)^min n d) +
        (1-h)^d*(1/Y/(i+1:ℝ)-γ)*(continuous i (1-(1-h)^n)-continuous i (1-(1-h)^min n d))) =
      A*e i n-γ*e (i+1) (min n d)+D*(e i n-e i (min n d)) := by
    unfold A D e
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have m1 := mul_le_mul ah (geom_diff hp hs i n) (abs_nonneg _) (by norm_num)
  have m2 := mul_le_mul gl (geom_diff hp hs (i+1) (min n d)) (abs_nonneg _) (by norm_num)
  have m3 := mul_le_mul du bl (abs_nonneg _) (by norm_num)
  change |A| * |e i n| ≤ 1*h at m1
  change |γ| * |e (i+1) (min n d)| ≤ 2*h at m2
  linarith only [m1,m2,m3]

lemma truncate_atom {m j n : ℕ} (jn : j < n) (h : ℝ) :
    (atom h (min n m)).a j = (atom h m).a j ∧ (atom h (min n m)).b j = (atom h m).b j := by
  rcases le_total m n with mn|nm
  · simp [min_eq_right mn]
  · simp only [min_eq_left nm,atom,min_eq_left jn.le,min_eq_left (jn.le.trans nm),
      if_neg (not_le.mpr jn),if_neg (not_le.mpr (jn.trans_le nm))]
    simp

lemma clip (h Y γ : ℝ) (d a b c n : ℕ) :
    cost h n Y γ (atom h d) (atom h a) (atom h b) (atom h c) =
    cost h n Y γ (atom h (min n d)) (atom h (min n a)) (atom h (min n b)) (atom h (min n c)) := by
  unfold cost
  refine sum_congr rfl fun j jq => ?_
  have jn := mem_range.mp jq
  simp only [inst,I,(truncate_atom (m:=d) jn h).1,(truncate_atom (m:=d) jn h).2,
    (truncate_atom (m:=a) jn h).1,(truncate_atom (m:=a) jn h).2,
    (truncate_atom (m:=b) jn h).1,(truncate_atom (m:=b) jn h).2,
    (truncate_atom (m:=c) jn h).1,(truncate_atom (m:=c) jn h).2]

lemma kernel_triangle {h x y z u v w r s t l : ℝ}
    (xl : 0 ≤ x) (xu : x ≤ 1) (yl : 0 ≤ y) (yu : y ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1)
    (a : |u| ≤ 11*h) (b : |v| ≤ 11*h) (c : |w| ≤ 11*h) (d : |r| ≤ 11*h)
    (e : |s| ≤ 11*h) (f : |t| ≤ 11*h) (g : |l| ≤ 11*h) :
    u + x*(v-w) + x*y*(r-s) + x*y*z*(t-l) ≤ 77*h := by
  have ub := (le_abs_self _).trans a
  have vb : v-w ≤ 22*h := by linarith only [abs_le.mp b,abs_le.mp c]
  have rb : r-s ≤ 22*h := by linarith only [abs_le.mp d,abs_le.mp e]
  have tb : t-l ≤ 22*h := by linarith only [abs_le.mp f,abs_le.mp g]
  have hp := (abs_nonneg _).trans a
  have estimate {q p : ℝ} (lq : 0 ≤ q) (uq : q ≤ 1) (ep : p ≤ 22*h) : q*p ≤ 22*h :=
    (mul_le_mul_of_nonneg_left ep lq).trans (mul_le_of_le_one_left (by linarith) uq)
  have xy := mul_nonneg xl yl
  have xy1 := mul_le_one₀ xu yl yu
  linarith only [ub,estimate xl xu vb,estimate xy xy1 rb,
    estimate (mul_nonneg xy zl) (mul_le_one₀ xy1 zl zu) tb]

end
end ClockExit

open ClockExit ClockPrivate
set_option maxHeartbeats 7000000

theorem condorcet_clock_retirement_continuous
    (h : ℝ) (hp : 0 < h) (hs : h < 1) (Y γ : ℝ)
    (yl : 1/2 ≤ Y) (gl : |γ| ≤ 2)
    (d a b c n : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    cost h n Y γ (atom h d) (atom h a) (atom h b) (atom h c) ≤
      kernel Y γ (stamp h n d) (stamp h n a) (stamp h n b) (stamp h n c) (1-(1-h)^n) + 77*h := by
  rw [clip,condorcet_clock_retirement_kernel h hp hs _ _ _ _ _ _ _
    (min_le_min_left _ ab) (min_le_min_left _ bc)]
  have l (i : ℕ) := pow_nonneg (sub_pos.mpr hs).le i
  have u (i : ℕ) : (1-h)^i ≤ 1 := pow_le_one₀ (sub_pos.mpr hs).le (by linarith)
  let e := primitive_diff hp hs yl gl (min n d)
  have q := kernel_triangle (l (min n a)) (u _) (l (min n b)) (u _) (l (min n c)) (u _)
    (e 3 (min n a)) (e 2 (min n b)) (e 2 (min n a)) (e 1 (min n c)) (e 1 (min n b))
    (e 0 n) (e 0 (min n c))
  simp only [kernel,rawKernel,stamp,atom,sub_sub_cancel,
    min_eq_right (min_le_left n a),min_eq_right (min_le_left n b),min_eq_right (min_le_left n c)]
  linarith only [q]
