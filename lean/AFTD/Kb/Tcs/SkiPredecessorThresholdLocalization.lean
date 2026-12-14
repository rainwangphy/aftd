import AFTD.Prelude
import AFTD.Kb.Tcs.SkiPredecessorLogThresholdBudget

/-!
# ski_predecessor_threshold_localization

Topic: online_algorithms   Node: e9f6ea72fcf2

Provenance: helper lemma. AFTD construction for OP-3377, derived from the two scalar recurrences in arXiv:2612.13287, §§6–7, for Conjecture 7.1.

Let 0<e≤1/100, r≥3−e² and 1≤z≤1+e. On a row with 0<u≤v and rh=(r+1)a+u, put L(b,x)=log max(zx,b) and C=L(h,u)−L(h,v)−L((r−z)a,u)+L((r−z)a,v). If C>0 then zu<h≤(z+6e²)u and C≤6e².
-/

namespace SkiTable
noncomputable section
open Real
set_option maxHeartbeats 1400000

lemma monotone_drop {z a b u v : ℝ} (hz : 0 < z) (hu : 0 < u) (huv : u ≤ v)
    (ab : a ≤ b) : L z a u - L z a v ≤ L z b u - L z b v := by
  have hv := hu.trans_le huv
  rcases le_total (z*v) b with hi|hi
  · have le := (mul_le_mul_of_nonneg_left huv hz.le).trans hi
    unfold L
    rw [max_eq_right le, max_eq_right hi, sub_self, sub_nonpos]
    exact log_le_log (lpos hz hu _) (max_le_max (mul_le_mul_of_nonneg_left huv hz.le) le_rfl)
  unfold L
  rw [max_eq_left hi, max_eq_left (ab.trans hi)]
  exact sub_le_sub (log_le_log (lpos hz hu _) (max_le_max le_rfl ab)) le_rfl

lemma active {r z a h u v : ℝ} (hz : 0 < z) (hu : 0 < u) (huv : u ≤ v)
    (pos : 0 < charge r z a h u v) : z*u < h ∧ (r-z)*a < h := by
  have hv := hu.trans_le huv
  unfold charge at pos
  rw [sub_pos] at pos
  constructor
  · by_contra! he
    have he' := he.trans (mul_le_mul_of_nonneg_left huv hz.le)
    have le := monotone_drop hz hu huv (show min h ((r-z)*a) ≤ (r-z)*a from min_le_right ..)
    have hf := (min_le_left h ((r-z)*a)).trans he
    have hf' := (min_le_left h ((r-z)*a)).trans he'
    unfold L at le pos
    rw [max_eq_left he, max_eq_left he'] at pos
    rw [max_eq_left hf, max_eq_left hf'] at le
    exact pos.not_ge le
  · exact lt_of_not_ge fun ha => pos.not_ge (monotone_drop hz hu huv ha)

lemma log_estimate {r z a h u v t : ℝ} (hz : 1 ≤ z) (hu : 0 < u) (huv : u ≤ v)
    (hh : z*u < h) (ha : (r-z)*a < h) (ht : h - z*u ≤ t*u) (tp : 0 ≤ t) :
    charge r z a h u v ≤ t := by
  have zp : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hv := hu.trans_le huv
  have lu := log_le_log (mul_pos zp hu) (le_max_left (z*u) ((r-z)*a))
  have lv := log_le_log (lpos zp hv _) (max_le_max (le_refl (z*v)) ha.le)
  have ly : log h - log (z*u) ≤ t := by
    have hp := (mul_pos zp hu).trans hh
    rw [← log_div hp.ne' (mul_pos zp hu).ne']
    apply le_trans (log_le_sub_one_of_pos (div_pos hp (mul_pos zp hu)))
    rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos zp hu)]
    linarith only [ht,mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le hz) tp]
  unfold charge L
  rw [max_eq_right hh.le]
  linarith only [lu,lv,ly]

end
end SkiTable

namespace SkiTable
set_option maxHeartbeats 1500000
lemma confinement {r z a h u e : ℝ} (he : 0 < e) (small : e ≤ 1/100)
    (hr : 3-e^2 ≤ r) (hz : 1 ≤ z) (hz' : z ≤ 1+e)
    (hu : 0 < u) (eq : r*h = (r+1)*a + u) (hh : z*u < h) (ha : (r-z)*a < h) :
    h - z*u ≤ 6*e^2*u := by
  have hr' : 29/10 ≤ r := by nlinarith
  have rp : 0 < r := by linarith
  let t := r*(r-z)-r-1
  have tb : r/2 ≤ t := by
    unfold t
    nlinarith [mul_nonneg rp.le (show 0 ≤ r-z-18/10 by linarith)]
  have gap : t*h < (r-z)*u := by
    unfold t
    linarith only [congrArg (fun x : ℝ => (r-z)*x) eq,
      mul_lt_mul_of_pos_left ha (show 0 < r+1 by linarith)]
  have err : (r-z)-t*z ≤ r*(3*e^2) := by
    have b : (z-1)^2 + (3-r)*z ≤ 3*e^2 := by
      have le := pow_le_pow_left₀ (sub_nonneg.mpr hz) (show z-1 ≤ e by linarith) 2
      linarith only [le, mul_le_mul_of_nonneg_right (show 3-r ≤ e^2 by linarith) (show 0 ≤ z by linarith),
        mul_le_mul_of_nonneg_left (show z ≤ 2 by linarith) (sq_nonneg e)]
    unfold t
    linarith only [mul_le_mul_of_nonneg_left b rp.le]
  apply le_of_mul_le_mul_left _ (show 0 < r/2 by positivity)
  linarith only [gap, mul_le_mul_of_nonneg_right tb (sub_nonneg.mpr hh.le),
    mul_le_mul_of_nonneg_right err hu.le]
end SkiTable

theorem ski_predecessor_threshold_localization {r z a h u v e : ℝ}
    (he : 0 < e) (small : e ≤ 1/100) (hr : 3-e^2 ≤ r) (hz : 1 ≤ z)
    (hz' : z ≤ 1+e) (hu : 0 < u) (huv : u ≤ v)
    (eq : r*h = (r+1)*a + u) (pos : 0 < SkiTable.charge r z a h u v) :
    z*u < h ∧ h ≤ (z+6*e^2)*u ∧ SkiTable.charge r z a h u v ≤ 6*e^2 := by
  obtain ⟨hh,ha⟩ := SkiTable.active (zero_lt_one.trans_le hz) hu huv pos
  have b := SkiTable.confinement he small hr hz hz' hu eq hh ha
  exact ⟨hh, by linarith only [b], SkiTable.log_estimate hz hu huv hh ha b (by positivity)⟩
