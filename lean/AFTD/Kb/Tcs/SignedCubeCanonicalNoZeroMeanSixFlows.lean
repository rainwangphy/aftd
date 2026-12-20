import AFTD.Prelude
import AFTD.Kb.Tcs.SixFlowZeroMeanColumn
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# signed_cube_canonical_no_zero_mean_six_flows

Topic: graphs   Node: b83096a3aaad

Provenance: helper lemma. OP-3587, signed cube obstruction direction

On the cube with the displayed signed vertex equations, whose six faces all have negative sign, twelve bounded congruent edge columns of zero mean cannot satisfy conservation at all eight vertices.
-/

namespace CubeSix
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- Score a doubled edge value. Invalid doubled values receive a penalty
-- larger than the combined positive contribution of the other eleven edges.
def w (v : ℤ) : ℤ :=
  let t := v.natAbs
  if t == 2 then 1 else if t == 10 then -5 else
    if t == 4 || t == 6 || t == 8 then 0 else -12

def pair (x y : ℤ) := w (x+y) + w (x-y)

def total (a b c d : ℤ) :=
  w (2*a) + w (2*b) + w (2*c) + w (2*d) +
  (pair (a+b) (c+d) + pair (a+b) (c-d)) +
  (pair (a-b) (c+d) + pair (a-b) (c-d))

lemma wn (v : ℤ) : w (-v) = w v := by simp [w]

lemma pn (x y : ℤ) : pair (-x) y = pair x y := by
  unfold pair
  rw [show -x+y = -(x-y) by ring, show -x-y = -(x+y) by ring, wn, wn, add_comm]

lemma np (x y : ℤ) : pair x (-y) = pair x y := by
  unfold pair
  rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm]

lemma ta (a b c d : ℤ) : total (-a) b c d = total a b c d := by
  unfold total
  rw [mul_neg, wn, show -a+b = -(a-b) by ring, show -a-b = -(a+b) by ring,
    pn, pn, pn, pn]
  ring

lemma tb (a b c d : ℤ) : total a (-b) c d = total a b c d := by
  unfold total
  rw [mul_neg, wn, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

lemma tc (a b c d : ℤ) : total a b (-c) d = total a b c d := by
  unfold total
  rw [mul_neg, wn, show -c+d = -(c-d) by ring, show -c-d = -(c+d) by ring,
    np, np, np, np]
  ring

lemma td (a b c d : ℤ) : total a b c (-d) = total a b c d := by
  unfold total
  rw [mul_neg, wn, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

lemma small : ∀ a b c d : Fin 5,
    total (a.val+1) (b.val+1) (c.val+1) (d.val+1) < 0 := by
  decide +kernel

lemma rep {x : ℤ} (h : 1 ≤ |x| ∧ |x| ≤ 5) :
    ∃ a : Fin 5, (x = a.val + 1 ∨ x = -(a.val + 1 : ℤ)) := by
  refine ⟨⟨x.natAbs-1, ?_⟩, ?_⟩ <;> simp only [abs_eq_max_neg] at * <;> omega

lemma negative {a b c d : ℤ}
    (ha : 1 ≤ |a| ∧ |a| ≤ 5) (hb : 1 ≤ |b| ∧ |b| ≤ 5)
    (hc : 1 ≤ |c| ∧ |c| ≤ 5) (hd : 1 ≤ |d| ∧ |d| ≤ 5) :
    total a b c d < 0 := by
  obtain ⟨i, hi⟩ := rep ha
  obtain ⟨j, hj⟩ := rep hb
  obtain ⟨k, hk⟩ := rep hc
  obtain ⟨l, hl⟩ := rep hd
  have ea : total a b c d = total (i.val+1) b c d := by
    rcases hi with rfl|rfl <;> simp only [ta]
  rw [ea]
  have eb : total (i.val+1) b c d = total (i.val+1) (j.val+1) c d := by
    rcases hj with rfl|rfl <;> simp only [tb]
  rw [eb]
  have ec : total (i.val+1) (j.val+1) c d = total (i.val+1) (j.val+1) (k.val+1) d := by
    rcases hk with rfl|rfl <;> simp only [tc]
  rw [ec]
  rcases hl with rfl|rfl
  · exact small i j k l
  · rw [td]
    exact small i j k l

lemma linear {x y : ℤ} (hx : 1 ≤ |x| ∧ |x| ≤ 5) (hy : 6 ∣ x-y) :
    w (2*x) = (if y % 6 = 1 then 1 else if y % 6 = 5 then -1 else 0) * x := by
  have hm : x % 6 = y % 6 := by omega
  rw [← hm]
  obtain ⟨h1,h2⟩ := abs_le.mp hx.2
  interval_cases x <;> first | rfl | norm_num [w] at *
end CubeSix

namespace CubeSix
open Finset

variable {m : ℕ}

lemma zero {hm : 0 < m} {f : Fin m → ℤ} (h : six_flow_zero_mean_column hm f) :
    ∑ i, w (2*f i) = 0 := by
  simp_rw [fun i => linear (h.1 i) (h.2.1 i)]
  rw [← mul_sum, h.2.2, mul_zero]

set_option maxHeartbeats 1200000 in
lemma at_row {a b c d x y z u p q r s : ℤ}
    (ha : 1 ≤ |a| ∧ |a| ≤ 5) (hb : 1 ≤ |b| ∧ |b| ≤ 5)
    (hc : 1 ≤ |c| ∧ |c| ≤ 5) (hd : 1 ≤ |d| ∧ |d| ≤ 5)
    (h : a+x+p=0 ∧ -a+y+q=0 ∧ b + -x+r=0 ∧ b + -y+s=0 ∧
      c+z + -p=0 ∧ c+u + -q=0 ∧ d+z + -r=0 ∧ -d+u + -s=0) :
    w (2*a) + w (2*b) + w (2*c) + w (2*d) +
    (w (2*z) + w (2*y) + (w (2*r) + w (2*p))) +
    (w (2*q) + w (2*s) + (w (2*x) + w (2*u))) < 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  rw [show 2*z = -(a+b+(c+d)) by omega, wn,
      show 2*y = a+b-(c+d) by omega,
      show 2*r = -(a+b+(c-d)) by omega, wn,
      show 2*p = -(a+b-(c-d)) by omega, wn,
      show 2*q = a-b+(c+d) by omega,
      show 2*s = a-b-(c+d) by omega,
      show 2*x = -(a-b+(c-d)) by omega, wn,
      show 2*u = a-b-(c-d) by omega]
  exact negative ha hb hc hd
end CubeSix

open CubeSix Finset in

theorem signed_cube_canonical_no_zero_mean_six_flows {m : ℕ} (hm : 0 < m)
    (a b c d x y z u p q r s : Fin m → ℤ)
    (ha : six_flow_zero_mean_column hm a) (hb : six_flow_zero_mean_column hm b)
    (hc : six_flow_zero_mean_column hm c) (hd : six_flow_zero_mean_column hm d)
    (hx : six_flow_zero_mean_column hm x) (hy : six_flow_zero_mean_column hm y)
    (hz : six_flow_zero_mean_column hm z) (hu : six_flow_zero_mean_column hm u)
    (hp : six_flow_zero_mean_column hm p) (hq : six_flow_zero_mean_column hm q)
    (hr : six_flow_zero_mean_column hm r) (hs : six_flow_zero_mean_column hm s)
    (H : ∀ i, a i+x i+p i=0 ∧ -a i+y i+q i=0 ∧ b i + -x i+r i=0 ∧ b i + -y i+s i=0 ∧
      c i+z i + -p i=0 ∧ c i+u i + -q i=0 ∧ d i+z i + -r i=0 ∧ -d i+u i + -s i=0) :
    False := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have bad := Finset.sum_neg
    (fun i _ => at_row (ha.1 i) (hb.1 i) (hc.1 i) (hd.1 i) (H i)) (univ_nonempty (α := Fin m))
  simp only [sum_add_distrib, zero ha, zero hb, zero hc, zero hd, zero hx, zero hy,
    zero hz, zero hu, zero hp, zero hq, zero hr, zero hs,
    add_zero, lt_self_iff_false] at bad
