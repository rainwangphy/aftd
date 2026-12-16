import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularKernel
import AFTD.Kb.Tcs.C

/-!
# jacobi_fisher_angular_weight_shift

Topic: combinatorics   Node: 5ebfa1989ada

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Obtain summability by a telescoping term and an explicit remainder bound. The shift is termwise, with a vanishing term at the upper endpoint. Pairwise comparison also gives the ratio inequalities used in sign transfer.

For L>0, q≥1 and naturals h≤k the angular series weights satisfy (L+k+1)w(L,q,k+1,h+1)=(k−h)w(L,q+1,k,h+1)+(L+h)w(L,q+1,k,h).
-/

open Finset Filter Topology
namespace JFAng
noncomputable section
set_option maxHeartbeats 1000000
variable {L q Q : ℝ} {k h g : ℕ}

def t (L q : ℝ) (k h i : ℕ) :=
  r (k+L+1) i * r (L+1/2) i /
    (r (q+k+L+1/2) (i+1)*r (L+h) (i+1))
def w (L q : ℝ) (k h : ℕ) := ∑' i, t L q k h i
def err (L q : ℝ) (k h i : ℕ) :=
  r (k+L+1) i * r (L+1/2) i /
    (r (q+k+L+1/2) i*r (L+h+1) i)

lemma tp (hl : 0<L) (hq : 1≤q) (k h i : ℕ) : 0 < t L q k h i := by
  have q' : 0<q := by linarith
  exact div_pos (mul_pos (rp (by positivity) _) (rp (by positivity) _))
    (mul_pos (rp (by positivity) _) (rp (by positivity) _))

lemma ep (hl : 0<L) (hq : 1≤q) (k h i : ℕ) : 0 < err L q k h i := by
  have q' : 0<q := by linarith
  exact div_pos (mul_pos (rp (by positivity) _) (rp (by positivity) _))
    (mul_pos (rp (by positivity) _) (rp (by positivity) _))

lemma et (hl : 0<L) (hq : 1≤q) (k h i : ℕ) :
    (q+h)*(L+h)*t L q k h i + (k-(h:ℝ))*(h+1/2:ℝ)*t L q k (h+1) i =
      err L q k h i - err L q k h (i+1) := by
  have q' : 0<q := by linarith
  unfold t err
  rw [rf (L+h),Nat.cast_add, Nat.cast_one,← add_assoc L (h:ℝ) 1]
  simp only [rl]
  have d := rp (show 0<L+h+1 by positivity) i
  have d' := rp (show 0<q+k+L+1/2 by positivity) i
  field_simp
  ring

lemma total (hl : 0<L) (hq : 1≤q) (k h n : ℕ) :
    (q+h)*(L+h)*(∑ i ∈ range n, t L q k h i) +
      (k-(h:ℝ))*(h+1/2:ℝ)*(∑ i ∈ range n, t L q k (h+1) i) = 1-err L q k h n := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  simp_rw [et hl hq]
  rw [sum_range_sub']
  simp [err]

lemma summ (hl : 0<L) (hq : 1≤q) (k h : ℕ) (hk : h≤k) :
    Summable (t L q k h) := by
  have q' : 0<q := by linarith
  refine summable_of_sum_range_le (c := 1 / ((q+h)*(L+h))) (fun i => (tp hl hq k h i).le)
    (fun n => ?_)
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hn : 0 ≤ (k:ℝ)-h := sub_nonneg.mpr (by exact_mod_cast hk)
  have p := mul_nonneg (mul_nonneg hn (show (0:ℝ)≤h+1/2 by positivity))
    (sum_nonneg (s:=range n) (fun i _ => (tp hl hq k (h+1) i).le))
  linarith only [p,total hl hq k h n,ep hl hq k h n]

lemma wp (hl : 0<L) (hq : 1≤q) (hk : h≤k) : 0 < w L q k h :=
  (summ hl hq k h hk).tsum_pos (fun i => (tp hl hq k h i).le) 0 (tp hl hq k h 0)

lemma err_sq (hl : 0<L) (hq : 1≤q) (k h n : ℕ) :
    (err L q k h n)^2*(L+1/2+n) ≤ L+1/2 := by
  have q' : 0<q := by linarith
  induction n with
  | zero => simp [err]
  | succ n e =>
    apply le_trans _ e
    have a : 0 ≤ (k:ℝ)+L+1+n := by positivity
    have b : (k:ℝ)+L+1+n ≤ q+k+L+1/2+n := by linarith
    have c : (L+1/2+n)*(L+1/2+n+1) ≤ (L+h+1+n)^2 := by
      apply le_trans _ (pow_le_pow_left₀ (show 0≤L+1+n by positivity)
        (show L+1+n≤L+h+1+n by linarith [Nat.cast_nonneg (α:=ℝ) h]) 2)
      nlinarith
    have d := rp (show 0<L+h+1 by positivity) n
    have d' := rp (show 0<q+k+L+1/2 by positivity) n
    have u := rp (show 0<(k:ℝ)+L+1 by positivity) n
    have v := rp (show 0<L+1/2 by positivity) n
    have eq : err L q k h (n+1) = err L q k h n *
        ((k+L+1+n)*(L+1/2+n)/((q+k+L+1/2+n)*(L+h+1+n))) := by
      unfold err
      simp only [rl,div_eq_mul_inv,mul_inv_rev]
      ring
    rw [eq,mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    push_cast
    field_simp
    nlinarith only [mul_le_mul (pow_le_pow_left₀ a b 2) c (by positivity) (by positivity)]

lemma err_lim (hl : 0<L) (hq : 1≤q) (k h : ℕ) :
    Tendsto (err L q k h) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℕ => (L+1/2)/(L+1/2+n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => show (n:ℝ) ≤ L+1/2+n by linarith) tendsto_natCast_atTop_atTop)
  have u := e.sqrt
  rw [Real.sqrt_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun n => (ep hl hq k h n).le) (fun n => ?_)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).mpr (err_sq hl hq k h n))

lemma back (hl : 0<L) (hq : 1≤q) (hk : h≤k) :
    (q+h)*(L+h)*w L q k h+(k-(h:ℝ))*(h+1/2:ℝ)*w L q k (h+1)=1 := by
  have e : Tendsto (fun n => (k-(h:ℝ))*(h+1/2:ℝ)*∑ i ∈ range n, t L q k (h+1) i)
      atTop (𝓝 ((k-(h:ℝ))*(h+1/2:ℝ)*w L q k (h+1))) := by
    rcases hk.eq_or_lt with eq|lt
    · subst h; simp
    exact ((summ hl hq k (h+1) lt).hasSum.tendsto_sum_nat).const_mul _
  have s := (((summ hl hq k h hk).hasSum.tendsto_sum_nat).const_mul ((q+h)*(L+h))).add e
  have e' := (tendsto_const_nhds (x:=(1:ℝ))).sub (err_lim hl hq k h)
  simp only [sub_zero] at e'
  apply tendsto_nhds_unique s
  simpa only [total hl hq] using e'

lemma cov (n : ℕ) (f g x : ℕ → ℝ)
    (fg : ∀ i j, i ≤ j → j < n → f i*g j ≤ f j*g i)
    (hx : ∀ i j, i ≤ j → j < n → x j ≤ x i) :
    (∑ i ∈ range n, f i*x i)*(∑ i ∈ range n, g i) ≤
    (∑ i ∈ range n, f i)*(∑ i ∈ range n, g i*x i) := by
  let T := fun i j => f i*g j*(x j-x i)
  have e (i j : ℕ) (ij : i≤j) (jn : j<n) : 0≤T i j+T j i := by
    unfold T
    linarith only [mul_nonneg (sub_nonneg.mpr (fg i j ij jn)) (sub_nonneg.mpr (hx i j ij jn))]
  have p : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (T i j+T j i) := by
    apply sum_nonneg; intro i hi
    apply sum_nonneg; intro j hj
    rcases le_total i j with ij|ji
    · exact e i j ij (mem_range.mp hj)
    rw [add_comm]
    exact e j i ji (mem_range.mp hi)
  simp only [sum_add_distrib] at p
  rw [sum_comm (f:=fun i j => T j i)] at p
  have u : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, T i j := by linarith
  apply sub_nonneg.mp
  simp only [sum_mul_sum,← sum_sub_distrib]
  refine u.trans (le_of_eq ?_)
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  unfold T
  ring

lemma tr (hl : 0<L) (hq : 1≤q) (k h i : ℕ) :
    t L q k (h+1) i = t L q k h i * ((L+h)/(L+h+1+i)) := by
  have q' : 0<q := by linarith
  unfold t
  rw [rf (L+h),Nat.cast_add,Nat.cast_one,← add_assoc L (h:ℝ) 1,rl (L+h+1)]
  have d := rp (show 0<L+h+1 by positivity) i
  have d' := rp (show 0<q+k+L+1/2 by positivity) (i+1)
  field_simp

lemma trn (_hl : 0<L) (_hq : 1≤q) (k h i : ℕ) :
    t L q k h (i+1) = t L q k h i *
      (((k:ℝ)+L+1+i)*(L+1/2+i)/((q+k+L+1/2+↑(i+1))*(L+h+↑(i+1)))) := by
  unfold t
  rw [rl (k+L+1), rl (L+1/2), rl (q+k+L+1/2) (i+1), rl (L+h) (i+1)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma torder (hl : 0<L) (hq : 1≤q) (hqQ : q≤Q) (hg : h≤g) (k i j : ℕ) (ij : i≤j) :
    t L q k h i*t L Q k g j ≤ t L q k h j*t L Q k g i := by
  have q' : 0<q := by linarith
  have e := hq.trans hqQ
  have hg' : (h:ℝ) ≤ g := by exact_mod_cast hg
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [trn hl e, trn hl hq,← mul_assoc, mul_right_comm _ _ (t L Q k g i)]
    apply mul_le_mul ih _ (by have : 0<Q := (by linarith); positivity)
      (mul_nonneg (tp hl hq _ _ _).le (tp hl e _ _ _).le)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

lemma order (hl : 0<L) (hq : 1≤q) (hqQ : q≤Q) (hg : h≤g) (gk : g<k) :
    w L q k (h+1)*w L Q k g ≤ w L q k h*w L Q k (g+1) := by
  have e := hq.trans hqQ
  have a := (summ hl hq k (h+1) (by omega)).hasSum.tendsto_sum_nat
  have b := (summ hl e k g gk.le).hasSum.tendsto_sum_nat
  have c := (summ hl hq k h (by omega)).hasSum.tendsto_sum_nat
  have d := (summ hl e k (g+1) gk).hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' (a.mul b) (c.mul d) (fun n => ?_)
  simp only [tr hl hq k h,tr hl e k g]
  refine le_trans (cov n _ _ _
    (fun i j ij _ => torder hl hq hqQ hg k i j ij) ?_) ?_
  · exact fun i j ij _ => div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by have : (i:ℝ) ≤ j := by exact_mod_cast ij
          linarith)
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => (tp hl hq _ _ i).le)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (tp hl e _ _ _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have s : (h:ℝ) ≤ g := by exact_mod_cast hg
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_weight_shift {L q : ℝ} {k h : ℕ} (hl : 0<L) (hq : 1≤q) (hk : h≤k) :
    (L+k+1)*w L q (k+1) (h+1) =
      (k-(h:ℝ))*w L (q+1) k (h+1)+(L+h)*w L (q+1) k h := by
  have e : 1≤q+1 := by linarith
  have a := ((summ hl hq (k+1) (h+1) (by omega)).hasSum.tendsto_sum_nat).const_mul (L+k+1)
  have b := ((summ hl e k h hk).hasSum.tendsto_sum_nat).const_mul (L+h)
  have c : Tendsto (fun n => (k-(h:ℝ))*∑ i ∈ range n, t L (q+1) k (h+1) i)
      atTop (𝓝 ((k-(h:ℝ))*w L (q+1) k (h+1))) := by
    rcases hk.eq_or_lt with eq|lt
    · subst h; simp
    exact ((summ hl e k (h+1) lt).hasSum.tendsto_sum_nat).const_mul _
  refine tendsto_nhds_unique a ((c.add b).congr (fun n => ?_))
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold t
  push_cast
  have pr : ∀ x : ℝ, ∀ j : ℕ, x*r (x+1) j = r x j*(x+j) :=
    fun x j => by rw [←rf,rl]
  have p : 0< (k:ℝ)+L+1 := by positivity
  have s : r (↑k+1+L+1) i = r (↑k+L+1) i*(↑k+L+1+i)/(↑k+L+1) := by
    rw [show (k:ℝ)+1+L+1=k+L+1+1 by ring,← pr]
    field_simp
  rw [s,show q+(↑k+1)+L+1/2=q+1+k+L+1/2 by ring,← add_assoc L (h:ℝ) 1,rf (L+h),
    rl (L+h+1)]
  have d := rp (show 0<L+h+1 by positivity) i
  have q' : 0<q := by linarith
  have d' := rp (show 0<q+1+k+L+1/2 by positivity) (i+1)
  field_simp
  ring
