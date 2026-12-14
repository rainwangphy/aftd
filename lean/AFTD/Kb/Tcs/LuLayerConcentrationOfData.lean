import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# lu_layer_concentration_of_data

Topic: graphs   Node: 80b1e6ede2a5

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

Let q be real and n,m,d natural. Suppose nonnegative sequences a and f satisfy the degree partition, upper recurrence, support and error assumptions in LUMass.Data q n a f. Put R=16d²+11. If 2≤d, n²≤q^floor(d/2) and 2R≤m≤n, then (m−R)(q−1) times the sum of q^s a_s over s<m is at most (m+7R) q^m a_m.
-/

namespace LUMass
open Finset
noncomputable section
def acc (a : ℕ → ℝ) (m : ℕ) := ∑ s ∈ range m, a s

structure Data (q : ℝ) (n : ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  field : 5 ≤ q
  pos : ∀ m, 0 ≤ a m
  posf : ∀ j m, 0 ≤ f j m
  low : ∀ j m, m < j → f j m = 0
  total : ∀ m : ℕ, (m:ℝ)*a m = ∑ s ∈ range m, f (m-s) m
  upper : ∀ j s, 1 ≤ j → f j (j+s) ≤ 2*a s + f j s/q^j
  error : ∀ j s, 2 ≤ j → |f j (j+s)-a s| ≤
    ((2*j+3*n:ℝ)/q^(j/2))*a s + 2*f j s/q^j

variable {q : ℝ} {n : ℕ} {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
variable (h : Data q n a f)
include h

lemma Data.mono {s m : ℕ} (u : s ≤ m) : acc a s ≤ acc a m :=
  sum_le_sum_of_subset_of_nonneg (range_mono u) (fun i _ _ => h.pos i)

lemma Data.acc_pos (m : ℕ) : 0 ≤ acc a m := sum_nonneg (fun i _ => h.pos i)

lemma Data.at_le {s m : ℕ} (u : s < m) : a s ≤ acc a m :=
  single_le_sum (fun i _ => h.pos i) (mem_range.mpr u)

lemma Data.qpow {j : ℕ} (l : 1 ≤ j) : (5:ℝ) ≤ q^j :=
  h.field.trans (le_self_pow₀ (by linarith [h.field]) (by omega))

lemma Data.residue (j m : ℕ) (hj : 1 ≤ j) : f j m ≤ 3*acc a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  by_cases l : m < j
  · rw [h.low j m l];exact mul_nonneg (by norm_num) (h.acc_pos _)
  let s := m-j
  have hs : j+s=m := by unfold s;omega
  have hu := h.upper j s hj
  rw [hs] at hu
  have hv := (ih s (by omega)).trans (mul_le_mul_of_nonneg_left
    (h.mono (show s ≤ m by omega)) (by norm_num))
  have hw : f j s/q^j ≤ acc a m := by
    have lt := h.qpow hj
    apply (div_le_iff₀ (by linarith : 0 < q^j)).mpr
    nlinarith only [h.acc_pos m,hv,lt]
  linarith only [hu,hw,h.at_le (show s < m by omega)]

omit h in
lemma geom (hq : 5 ≤ q) (m : ℕ) : ∑ s ∈ range m, 1/q^(m-s) ≤ 1/4 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have eq (s : ℕ) (hs : s ∈ range m) : 1/q^(m+1-s)=1/q^(m-s)/q := by
      have lt := mem_range.mp hs
      rw [show m+1-s=m-s+1 by omega,pow_succ,div_mul_eq_div_div]
    rw [sum_range_succ,sum_congr rfl eq,←sum_div,show m+1-m=1 by omega,pow_one,←add_div]
    exact (div_le_iff₀ (by linarith : 0 < q)).mpr (by linarith)

lemma Data.coarse (m : ℕ) : (m:ℝ)*a m ≤ 3*acc a m := by
  rw [h.total]
  calc
    _ ≤ ∑ s ∈ range m, (2*a s + 3*acc a m*(1/q^(m-s))) := by
      apply sum_le_sum
      intro s hs
      have lt := mem_range.mp hs
      have hu := h.upper (m-s) s (by omega)
      rw [Nat.sub_add_cancel lt.le] at hu
      have b := (h.residue (m-s) s (by omega)).trans
        (mul_le_mul_of_nonneg_left (h.mono lt.le) (by norm_num))
      rw [←mul_div_assoc,mul_one]
      exact hu.trans (add_le_add_right (div_le_div_of_nonneg_right b
        (pow_nonneg (by linarith [h.field]) _)) _)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,←acc]
      have b := mul_le_mul_of_nonneg_left (geom h.field m)
        (show 0 ≤ 3*acc a m by have := h.acc_pos m;positivity)
      linarith [h.acc_pos m]

lemma Data.refined (j m : ℕ) (hj : 1 ≤ j) :
    (m:ℝ)*f j m ≤ 12*j*acc a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  have u := h.acc_pos m
  by_cases l : m < j
  · rw [h.low _ _ l,mul_zero]; positivity
  let s := m-j
  have hs : j+s=m := by unfold s;omega
  have le : acc a s ≤ acc a m := h.mono (by omega)
  have hv := (ih s (by omega)).trans (mul_le_mul_of_nonneg_left le (by positivity))
  have hc := (h.coarse s).trans (mul_le_mul_of_nonneg_left le (by norm_num))
  have hu := h.upper j s hj
  rw [hs] at hu
  have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) s)
  have h2 := mul_le_mul_of_nonneg_left (h.residue j m hj) (Nat.cast_nonneg (α:=ℝ) j)
  have hw : (s:ℝ)*(f j s/q^j) ≤ 3*j*acc a m := by
    have lt := h.qpow hj
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < q^j)]
    have : 0 ≤ (j:ℝ)*acc a m := by positivity
    linarith only [hv,this,mul_le_mul_of_nonneg_left lt this]
  have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have ht : (j:ℝ)+s=m := by exact_mod_cast hs
  linarith only [h1,h2,hw,hc,mul_le_mul_of_nonneg_right hj1 u,congrArg (fun z => z*f j m) ht]

end
end LUMass

namespace LUMass
open Finset
noncomputable section
variable {q : ℝ} {n m d : ℕ} {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
variable (h : Data q n a f)
include h

lemma Data.near {s j : ℕ} (hs : j+s=m) (hj : 1 ≤ j) :
    (m:ℝ)*|f j m-a s| ≤ 16*j*acc a m := by
  have H : (j:ℝ)+s=m := by exact_mod_cast hs
  have l : (1:ℝ) ≤ j := by exact_mod_cast hj
  have up := h.at_le (show s < m by omega)
  have v := h.acc_pos m
  have ha := (h.coarse s).trans (mul_le_mul_of_nonneg_left (h.mono (show s ≤ m by omega))
    (by norm_num))
  have ht := mul_le_mul_of_nonneg_left
    (show |f j m - a s| ≤ f j m+a s by rw [abs_le];constructor <;> linarith [h.posf j m,h.pos s])
    (Nat.cast_nonneg (α:=ℝ) m)
  have hj0 : 0 ≤ (j:ℝ) := by positivity
  linarith only [ht,ha,h.refined j m hj,mul_le_mul_of_nonneg_left up hj0,
    congrArg (fun z => z*a s) H,mul_le_mul_of_nonneg_right l v]

lemma Data.far (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (hm : 0 < m) (mn : m ≤ n)
    {s j : ℕ} (hs : j+s=m) (hj : d ≤ j) :
    (m:ℝ)*|f j m-a s| ≤ 5*a s+6*acc a m/m := by
  have q0 : 1 ≤ q := by linarith [h.field]
  have m0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have jm : (j:ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have mm : (m:ℝ) ≤ n := by exact_mod_cast mn
  have ge := hq.trans (pow_le_pow_right₀ q0 (show d/2 ≤ j/2 by omega))
  have ge' := hq.trans (pow_le_pow_right₀ q0 (show d/2 ≤ j by omega))
  have u : (m:ℝ)*((2*j+3*n:ℝ)/q^(j/2)) ≤ 5 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < q^(j/2))]
    nlinarith
  have v : (m:ℝ)*(2*f j s/q^j) ≤ 6*acc a m/m := by
    have l := (h.residue j s (by omega)).trans
      (mul_le_mul_of_nonneg_left (h.mono (show s ≤ m by omega)) (by norm_num))
    have v0 : (m:ℝ)^2 ≤ q^j := by nlinarith
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity : 0 < q^j) m0]
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_right v0 (h.acc_pos m)]
  have t := h.error j s (by omega)
  rw [hs] at t
  apply (mul_le_mul_of_nonneg_left t m0.le).trans
  rw [mul_add,←mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right u (h.pos s)) v

lemma Data.tight (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (hm : 0 < m) (mn : m ≤ n) :
    (m:ℝ)*|(m:ℝ)*a m-acc a m| ≤ (16*(d:ℝ)^2+11)*acc a m := by
  classical
  let B := acc a m
  have b0 : 0 ≤ B := h.acc_pos _
  have m0 : 0 < (m:ℝ) := by exact_mod_cast hm
  let c := fun s : ℕ => if m-s<d then 16*(d:ℝ)*B else 0
  have h1 (s) (l : s ∈ range m) :
      (m:ℝ)*|f (m-s) m-a s| ≤ c s + (5*a s+6*B/m) := by
    have ls := mem_range.mp l
    unfold c
    split
    next e =>
      have h' := h.near (Nat.sub_add_cancel ls.le) (show 1 ≤ m-s by omega)
      have u : ((m-s:ℕ):ℝ) ≤ d := by exact_mod_cast e.le
      have v : 0 ≤ 5*a s+6*B/m := by have := h.pos s;positivity
      exact h'.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left u (by norm_num)) b0).trans (le_add_of_nonneg_right v))
    next e =>
      rw [zero_add]
      exact h.far hd hq hm mn (Nat.sub_add_cancel ls.le) (le_of_not_gt e)
  have h2 : ∑ s ∈ range m, c s ≤ 16*(d:ℝ)^2*B := by
    let S := (range m).filter (fun s => m-s<d)
    have eq : ∑ s ∈ range m, c s = (S.card:ℝ)*(16*d*B) := by
      unfold c S
      rw [←sum_filter,sum_const,nsmul_eq_mul]
    have sz : S.card ≤ d := by
      have sub : S ⊆ Ico (m-d) m := by
        intro s hs
        obtain ⟨hs,h'⟩ := mem_filter.mp hs
        exact mem_Ico.mpr ⟨by omega,mem_range.mp hs⟩
      exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)
    rw [eq]
    apply (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ d by exact_mod_cast sz)
      (show 0 ≤ 16*(d:ℝ)*B by positivity)).trans
    exact le_of_eq (by ring)
  have aux : ∑ s ∈ range m, (5*a s+6*B/m) = 11*B := by
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range,←acc]
    unfold B
    field_simp
    ring
  have equ : (m:ℝ)*a m-acc a m = ∑ s ∈ range m,(f (m-s) m-a s) := by
    rw [h.total,acc,sum_sub_distrib]
  rw [equ]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) m0.le).trans
  rw [mul_sum]
  apply (sum_le_sum h1).trans
  rw [sum_add_distrib,aux,add_mul]
  exact add_le_add h2 le_rfl
end
end LUMass

namespace LUMass
open Finset
noncomputable section

def radius (d : ℕ) : ℝ := 16*(d:ℝ)^2+11

lemma radii (d : ℕ) : 1 ≤ radius d ∧ (d:ℝ) ≤ radius d := by
  unfold radius
  constructor <;> nlinarith [sq_nonneg ((d:ℝ)-1)]

lemma rational_bound {s m R : ℝ} (h : 0 ≤ s) (l : s ≤ m) (u : m ≤ 2*s)
    (e : m-s ≤ R) : m^2*(s+R) ≤ (m+6*R)*s^2 := by
  have z : 0 ≤ R := by linarith
  have m0 : 0 ≤ m := by linarith
  have h1 : m^2*R ≤ (4*s^2)*R :=
    mul_le_mul_of_nonneg_right (by nlinarith) z
  have h2 : m*s*(m-s) ≤ (2*s^2)*R :=
    mul_le_mul (by nlinarith) e (sub_nonneg.mpr l) (by positivity)
  linarith

variable {q : ℝ} {n m d : ℕ} {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
variable (h : Data q n a f)
include h

lemma Data.upper_at (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2))
    (hr : 2*radius d ≤ m) (mn : m ≤ n) (s : ℕ) (hs : s < m) (l : m ≤ s+d) :
    (m:ℝ)^2*a s ≤ (m+6*radius d)*acc a m := by
  obtain ⟨r1,rd⟩ := radii d
  have hm : (m:ℝ) ≤ s+(d:ℝ) := by exact_mod_cast l
  have hsm : (s:ℝ) ≤ m := by exact_mod_cast hs.le
  have s0 : 0 < (s:ℝ) := by linarith
  have u := h.tight hd hq (show 0 < s by exact_mod_cast s0) (hs.le.trans mn)
  have H : (s:ℝ)^2*a s ≤ (s+radius d)*acc a s := by
    have ha := mul_le_mul_of_nonneg_left (le_abs_self ((s:ℝ)*a s-acc a s)) s0.le
    unfold radius
    linarith only [ha,u]
  have H' := H.trans (mul_le_mul_of_nonneg_left (h.mono hs.le)
    (by linarith : 0 ≤ s+radius d))
  have e := rational_bound s0.le hsm (by linarith) (by linarith : (m:ℝ)-s ≤ radius d)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos s0)
  linarith only [mul_le_mul_of_nonneg_left H' (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right e (h.acc_pos m)]

lemma Data.cumulative (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2))
    (hr : 2*radius d ≤ m) (mn : m ≤ n) :
    (m:ℝ)^2*(q-1)*(∑ s ∈ range m, q^s*a s) ≤ (m+7*radius d)*acc a m*q^m := by
  let W := ((m:ℝ)+6*radius d)*acc a m
  have q1 : 1 ≤ q := by linarith [h.field]
  have r1 := (radii d).1
  have z := h.acc_pos m
  have wz : 0 ≤ W := mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m]) z
  have u (s) (hs : s ∈ range m) :
      (m:ℝ)^2*(q-1)*(q^s*a s) ≤ W*(q^s*(q-1)) + q^m*a s := by
    have lt := mem_range.mp hs
    have a0 := h.pos s
    have hz : 0 ≤ q-1 := sub_nonneg.mpr q1
    by_cases l : m ≤ s+d
    · apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ q^m*a s))
      have t : (m:ℝ)^2*a s ≤ W := h.upper_at hd hq hr mn s lt l
      exact (le_of_eq (by ring : (m:ℝ)^2*(q-1)*(q^s*a s) = (m:ℝ)^2*a s*(q^s*(q-1)))).trans
        (mul_le_mul_of_nonneg_right t (by positivity))
    · apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ W*(q^s*(q-1))))
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ a0
      have sm : (m:ℝ)^2 ≤ q^(d/2) := le_trans
        (by gcongr : (m:ℝ)^2 ≤ (n:ℝ)^2) hq
      calc
        _ ≤ q^(d/2) * q * q^s := by gcongr; linarith
        _ = q^(d/2+1+s) := by rw [pow_add,pow_succ]
        _ ≤ q^m := pow_le_pow_right₀ q1 (by omega)
  rw [mul_sum]
  apply (sum_le_sum u).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_mul,geom_sum_mul,←acc]
  unfold W at *
  have ha : 0 ≤ q^m * acc a m := by positivity
  linarith only [wz,ha,mul_le_mul_of_nonneg_right r1 ha]
end
end LUMass

open Finset LUMass in
theorem lu_layer_concentration_of_data {q : ℝ} {n m d : ℕ}
    {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ} (h : Data q n a f)
    (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2)) (hr : 2*radius d ≤ m) (mn : m ≤ n) :
    (m-radius d)*(q-1)*(∑ s ∈ range m, q^s*a s) ≤
      (m+7*radius d)*(q^m*a m) := by
  have r1 := (radii d).1
  have hm : 0 < (m:ℝ) := by linarith
  have hq1 : 0 ≤ q := by linarith [h.field]
  have v := h.tight hd hq (by exact_mod_cast hm) mn
  have e : (m-radius d)*acc a m ≤ (m:ℝ)^2*a m := by
    have l := mul_le_mul_of_nonneg_left (neg_le_abs ((m:ℝ)*a m-acc a m)) hm.le
    unfold radius
    linarith only [v,l]
  have u := mul_le_mul_of_nonneg_left (h.cumulative hd hq hr mn) (by linarith : 0 ≤ m-radius d)
  have t := mul_le_mul_of_nonneg_right e
    (show 0 ≤ (m+7*radius d)*q^m from mul_nonneg (by linarith) (by positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  linarith only [u,t]
