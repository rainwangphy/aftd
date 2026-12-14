import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_data_large_factor_density

Topic: graphs   Node: 038fee2574cb

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

Assume LUMass.Data q n a f, d≥2, n²≤q^floor(d/2), 128(16d²+11)≤m≤n. For each s<m/2 let w(s)≥0 with (m−s)w(s)=f(m−s,m). Then 3a_m is at most five times the sum of w(s) over these s.
-/

namespace LUMass
open Finset
noncomputable section
variable {q : ℝ} {n m d s : ℕ} {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
variable (h : Data q n a f)
include h

lemma Data.ends (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (mn : m ≤ n) :
    ((m:ℝ)-radius d)*acc a m ≤ (m:ℝ)^2*a m ∧
      (m:ℝ)^2*a m ≤ ((m:ℝ)+radius d)*acc a m := by
  by_cases eq : m=0
  · simp [eq,acc]
  have v := h.tight hd hq (Nat.pos_of_ne_zero eq) mn
  have l := mul_le_mul_of_nonneg_left (neg_le_abs ((m:ℝ)*a m-acc a m)) (Nat.cast_nonneg m)
  have u := mul_le_mul_of_nonneg_left (le_abs_self ((m:ℝ)*a m-acc a m)) (Nat.cast_nonneg m)
  unfold radius
  constructor <;> linarith only [v,l,u]

lemma Data.proportion (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (mn : m ≤ n)
    (sm : s ≤ m) :
    ((s:ℝ)-radius d)*acc a m ≤ (m:ℝ)*acc a s := by
  have z := (radii d).1
  rcases le_or_gt (s:ℝ) (radius d) with e|e
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (h.acc_pos _)).trans
      (mul_nonneg (Nat.cast_nonneg m) (h.acc_pos _))
  have strong (t : ℕ) (st : s ≤ t) (tn : t ≤ n) :
      ((s:ℝ)-radius d)*acc a t ≤ ((t:ℝ)-radius d)*acc a s := by
    induction t, st using Nat.le_induction with
    | base => exact le_rfl
    | succ t st ih =>
      have ih' := ih (by omega)
      have st' : (s:ℝ) ≤ t := by exact_mod_cast st
      have ht : 0 < (t:ℝ) - radius d := by linarith
      have step : ((t:ℝ)-radius d)*a t ≤ acc a t := by
        apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+radius d by linarith)
        linarith only [(h.ends hd hq (show t ≤ n by omega)).2,
          mul_nonneg (sq_nonneg (radius d)) (h.pos t)]
      have g : ((s:ℝ)-radius d)*a t ≤ acc a s := by
        apply le_of_mul_le_mul_left _ ht
        linarith only [mul_le_mul_of_nonneg_left step (sub_nonneg.mpr e.le),ih']
      rw [Nat.cast_succ,show acc a (t+1) = acc a t + a t by rw [acc,acc,sum_range_succ]]
      linarith only [ih',g]
  exact (strong m sm mn).trans (mul_le_mul_of_nonneg_right (by linarith) (h.acc_pos s))

lemma Data.mass_at (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (mn : m ≤ n)
    (sm : s ≤ m) :
    ((s:ℝ)-2*radius d)*acc a m ≤ (m:ℝ)*(s:ℝ)*a s := by
  have z := (radii d).1
  rcases le_or_gt (s:ℝ) (radius d) with e|e
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.acc_pos _)).trans
      (mul_nonneg (by positivity) (h.pos _))
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by linarith)
  linarith only [mul_le_mul_of_nonneg_left (h.proportion hd hq mn sm) (sub_nonneg.mpr e.le),
    mul_le_mul_of_nonneg_left (h.ends hd hq (sm.trans mn)).1 (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg (sq_nonneg (radius d)) (h.acc_pos m)]

lemma Data.high_term (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (mn : m ≤ n)
    (hr : 128*radius d ≤ m) (hs : s < (m+1)/2)
    {w : ℝ} (hw : 0 ≤ w) (he : ((m-s:ℕ):ℝ)*w = f (m-s) m) :
    ((m:ℝ)^2-10*m)*a s + ((s:ℝ)-2*radius d-12)*acc a m ≤ (m:ℝ)^3*w := by
  obtain ⟨r1,rd⟩ := radii d
  have hm : 0 < (m:ℝ) := by linarith
  have dn : 2*d ≤ m := by exact_mod_cast (show 2*(d:ℝ) ≤ m by linarith)
  have sm : s ≤ m := by omega
  have v := h.far hd hq (by omega) mn (Nat.sub_add_cancel sm) (show d ≤ m-s by omega)
  have low := mul_le_mul_of_nonneg_left (neg_le_abs (f (m-s) m-a s)) hm.le
  have z : (m:ℝ)*(a s-f (m-s) m) ≤ 5*a s+6*acc a m/m := by linarith only [v,low]
  have sm' : (s:ℝ) ≤ m := by exact_mod_cast sm
  have t : ((m:ℝ)+s)*((m:ℝ)*(a s-f (m-s) m)) ≤ 2*(m:ℝ)*(5*a s+6*acc a m/m) := by
    have b := h.pos s
    have c := h.acc_pos m
    exact (mul_le_mul_of_nonneg_left z (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [Nat.cast_sub sm] at he
  rw [show 2*(m:ℝ)*(5*a s+6*acc a m/m)=10*m*a s+12*acc a m by field_simp; ring] at t
  rw [←he] at t
  linarith only [t,h.mass_at hd hq mn sm,mul_nonneg (mul_nonneg hm.le (sq_nonneg (s:ℝ))) hw]

end
end LUMass

namespace LUMass
open Finset
noncomputable section

lemma half_estimate {m l R : ℝ} (r : 75 ≤ R) (hr : 128*R ≤ m) (hl : m ≤ 2*l) :
    3*m*(m+R) ≤ 5*((m-10)*(l-R) + (l*(l-1)/2-l*(2*R+12))) := by
  have u : 0 ≤ (l-m/2)*(m-2*R-45/2) :=
    mul_nonneg (by linarith) (by linarith)
  have v : 0 ≤ (l-m/2)*(l+m/2) := mul_nonneg (by linarith) (by linarith)
  have w : 0 ≤ m*(m-104*R-450) := mul_nonneg (by linarith) (by linarith)
  linarith only [r,u,v,w]

lemma half_sum (l : ℕ) (R : ℝ) :
    ∑ s ∈ range l, ((s:ℝ)-2*R-12) = (l:ℝ)*(l-1)/2-l*(2*R+12) := by
  have a : ∑ s ∈ range l, (s:ℝ) = (l:ℝ)*(l-1)/2 := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,ih,Nat.cast_succ];ring
  rw [sum_sub_distrib,sum_sub_distrib,a,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  ring

end
end LUMass

open Finset LUMass in
theorem lu_data_large_factor_density {q : ℝ} {n m d : ℕ}
    {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ} (h : Data q n a f)
    (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (hr : 128*radius d ≤ m) (mn : m ≤ n)
    (w : ℕ → ℝ) (hw : ∀ s < (m+1)/2, 0 ≤ w s)
    (he : ∀ s < (m+1)/2, ((m-s:ℕ):ℝ)*w s = f (m-s) m) :
    3*a m ≤ 5*∑ s ∈ range ((m+1)/2), w s := by
  let l := (m+1)/2
  have r : 75 ≤ radius d := by
    unfold radius
    nlinarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have hm : 0 < (m:ℝ) := by linarith
  have lm : l ≤ m := by unfold l;omega
  have ml : (m:ℝ) ≤ 2*l := by exact_mod_cast (show m ≤ 2*l by unfold l;omega)
  have main := sum_le_sum (s:=range l) fun s hs =>
    h.high_term hd hq mn hr (mem_range.mp hs) (hw s (mem_range.mp hs)) (he s (mem_range.mp hs))
  rw [sum_add_distrib,←mul_sum,←sum_mul,←mul_sum,half_sum,←acc] at main
  have bottom := mul_le_mul_of_nonneg_left (h.proportion hd hq mn lm)
    (show 0 ≤ (m:ℝ)-10 by linarith)
  have avg := mul_le_mul_of_nonneg_right (half_estimate r hr ml) (h.acc_pos m)
  have up := mul_le_mul_of_nonneg_left (h.ends hd hq mn).2 hm.le
  apply le_of_mul_le_mul_left _ (pow_pos hm 3)
  change _ ≤ _ * (5 * ∑ s ∈ range l, w s)
  linarith only [bottom,avg,main,up]
