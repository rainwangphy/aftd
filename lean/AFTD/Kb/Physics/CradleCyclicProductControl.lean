import AFTD.Prelude
import AFTD.Kb.Physics.CradleCyclicCotangentBound
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_cyclic_product_control

Topic: classical_mechanics   Node: acda79b84990

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Linearize each sine ratio at the wrapped integer. Use the prescribed separation for the near factors and the elementary reciprocal log bound elsewhere. Sum the quadratic errors by the radial estimate and the signed first-order terms by the cyclic cotangent bound.

Let M≥4, K=2M+1, I the integers from −M through M, W wrapping to I and S(x)=sin(πx/K). Assume |bⱼ−j|≤1 on I. Fix m∈I, |v−m|≤1 and K|S(v−bⱼ)|≥1/4 for all j≠m in I. With d(j)=bⱼ−j and C≥0 assume that on any interval of length h in 1 through M the sum of d(W(m+l))−d(W(m−l)) has magnitude ≤C√h. Then the product of |S(v−bⱼ)| over j≠m in I is positive and its log differs by at most 100100+8C from the sum of log|S(j)| over j≠0 in I.
-/

open Finset CradleCard Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 3600
namespace CradleCircle
noncomputable section
variable {M : ℕ} {C u : ℝ} {m j : ℤ}

lemma logarithm {x : ℝ} (p : 1/256 ≤ |x|) :
    |Real.log |x| - (x-1)| ≤ 256*(x-1)^2 := by
  have q : 0 < |x| := by linarith
  have a := Real.log_le_sub_one_of_pos q
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr q)
  rw [Real.log_inv] at b
  have l : |x|⁻¹-1 ≤ -(x-1)+256*(x-1)^2 := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ q]
    have e : |x|-1 ≤ |x-1| := by simpa using abs_sub_abs_le_abs_sub x 1
    have d : 1-|x| ≤ |x-1| := by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (1:ℝ) x
    have sq : (|x|-1)^2 ≤ (x-1)^2 := sq_le_sq.mpr (abs_le.mpr ⟨by linarith,e⟩)
    linarith only [sq,mul_le_mul_of_nonneg_left (le_abs_self x) q.le,
      mul_le_mul_of_nonneg_right p (sq_nonneg (x-1))]
  rw [abs_le]
  constructor
  · linarith only [l,b]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at a ⊢;linarith only [a,sq_nonneg (x-1)]
  rw [abs_of_nonpos h] at a ⊢
  nlinarith only [h,a,sq_nonneg x]

lemma close (t : ℝ) (h : |t| ≤ 1) : |sin t-t| ≤ |t|^2 := by
  have g := Real.sin_bound h
  have q := pow_le_pow_of_le_one (abs_nonneg t) h (show 2 ≤ 5 by omega)
  have r := pow_le_pow_of_le_one (abs_nonneg t) h (show 2 ≤ 3 by omega)
  have a := abs_sub_le (sin t) (t-t^3/6) t
  rw [show t-t^3/6-t= -(t^3/6) by ring,abs_neg,abs_div,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<6)] at a
  linarith only [g,a,q,r,sq_nonneg |t|]

lemma linear {d : ℤ} (p : 8 ≤ K M) (g : 1 ≤ K M*|S M d|) (s : |u| ≤ 2) :
    |Q M d u-1-u*slope M d| ≤ 100/K M := by
  let a := π*(d:ℝ)/K M
  let t := π*u/K M
  have k := kp M
  have st : |t| ≤ 8/K M := by
    unfold t
    rw [abs_div,abs_of_pos k,abs_mul,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ k.le
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg u),s]
  have sm : |t| ≤ 1 := st.trans ((div_le_one k).mpr p)
  have ma := close t sm
  have ns : 1 ≤ K M*|sin a| := g
  have ps : 0 < |sin a| := pos_of_mul_pos_right (by linarith : 0<K M*|sin a|) k.le
  have ne : sin a ≠ 0 := abs_pos.mp ps
  have trig : Q M d u-1-u*slope M d = (cos t-1)+cos a*(sin t-t)/sin a := by
    unfold Q slope S
    rw [mul_add,add_div,Real.sin_add]
    change (sin a*cos t+cos a*sin t)/sin a - 1 - u*(π/K M*cos a/sin a) = _
    unfold t;field_simp;ring
  rw [trig]
  apply le_trans (abs_add_le _ _)
  have ct : |cos t-1| ≤ |t| := by simpa using Real.abs_cos_sub_cos_le t 0
  have rt : |cos a*(sin t-t)/sin a| ≤ 64/K M := by
    rw [abs_div,abs_mul,div_le_div_iff₀ ps k]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one a)).trans ma) k.le)
    rw [le_div_iff₀ k] at st
    apply le_of_mul_le_mul_right _ k
    linarith only [pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) k.le) st 2,ns]
  apply le_trans (add_le_add (ct.trans st) rt)
  rw [←add_div];exact div_le_div_of_nonneg_right (by norm_num) k.le

lemma periodic_shift (hm : m ∈ I M) (hj : j ∈ (I M).erase m) {v : ℝ}
    (sn : 1/4 ≤ K M*|S M v|) (su : |v-((m:ℝ)-j)| ≤ 2) (p : 8 ≤ K M) :
    |(L M v-L M ((m:ℝ)-j))-(v-((m:ℝ)-j))*slope M (W M (m-j))| ≤
      50000*B 1 (R M m j)+100/K M := by
  let d := W M (m-j)
  let r := R M m j
  let u := v-((m:ℝ)-j)
  have l : 1 ≤ r := low hm hj
  have a : |S M ((m:ℝ)-j)|=|S M (d:ℝ)| := by
    simpa only [Int.cast_sub,add_zero] using periodic M (m-j) 0
  have b : |S M v|=|S M ((d:ℝ)+u)| := by
    have t := periodic M (m-j) u
    rw [Int.cast_sub,show (m:ℝ)-j+u=v by unfold u;ring] at t
    exact t
  have old := CradleCard.floor hm hj
  rw [a] at old
  have k := kp M
  have g : r ≤ K M*|S M (d:ℝ)| := by change 2*r ≤ _ at old;linarith
  have o := abs_pos.mpr (CradleCard.nz l g)
  have eq : |Q M d u|=|S M v|/|S M (d:ℝ)| := by rw [Q,abs_div,←b]
  have est : |Q M d u-1| ≤ 8/r := by
    simpa only [show (4:ℝ)*2=8 by norm_num] using (qest (u:=u) l g (show |u|≤2 from su))
  have bound : 1/256 ≤ |Q M d u| := by
    by_cases le : r ≤ 16
    · rw [eq,le_div_iff₀ o]
      apply le_of_mul_le_mul_left _ k
      have up : K M*|S M (d:ℝ)| ≤ 4*r := sine M d
      linarith only [up,sn,le]
    have h : 8/r ≤ 1/2 := by rw [div_le_iff₀ (by linarith)];linarith
    linarith only [(abs_le.mp (est.trans h)).1,le_abs_self (Q M d u)]
  have h := logarithm bound
  have h' := linear (u:=u) p (l.trans g) su
  have wr : L M v-L M ((m:ℝ)-j)=Real.log |Q M d u| := by
    have nv : 0 < |S M v| := pos_of_mul_pos_right (by linarith : 0<K M*|S M v|) k.le
    rw [eq,Real.log_div nv.ne' o.ne',L,L,a]
  have rel : 256*(Q M d u-1)^2 ≤ 50000*B 1 r := by
    have pr : 0 < r := by linarith
    have s := pow_le_pow_left₀ (abs_nonneg _) est 2
    rw [sq_abs] at s
    apply le_trans (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ)≤256))
    unfold B
    rw [Nat.cast_one]
    field_simp
    linarith
  rw [wr]
  exact (abs_sub_le _ (Q M d u-1) _).trans (add_le_add (h.trans rel) h')


end
end CradleCircle

theorem cradle_cyclic_product_control {M : ℕ} {C : ℝ} (pm : 4 ≤ M) (pc : 0 ≤ C)
    {m : ℤ} (hm : m ∈ CradleCard.I M) (b : ℤ → ℝ)
    (sb : ∀ j ∈ CradleCard.I M, |b j-(j:ℝ)| ≤ 1) (v : ℝ) (sv : |v-(m:ℝ)| ≤ 1)
    (sep : ∀ j ∈ (CradleCard.I M).erase m,
      1/4 ≤ CradleCard.K M*|CradleCard.S M (v-b j)|)
    (cost : let d := fun j : ℤ => b j-(j:ℝ)
      ∀ i j : Fin M, i ≤ j →
      |∑ l ∈ Finset.Icc i j, (d (CradleCard.W M (m+((l.val:ℤ)+1)))-
        d (CradleCard.W M (m-((l.val:ℤ)+1))))| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    0 < CradleCard.D M b m v ∧
      |Real.log (CradleCard.D M b m v)-CradleCard.H M 0| ≤ 100100+8*C := by
  let d := fun j : ℤ => b j-(j:ℝ)
  let A := (I M).erase m
  let f := fun j => (v-m-d j)*CradleCircle.slope M (W M (m-j))
  have upper : |∑ j ∈ A, f j| ≤ 8*C :=
    cradle_cyclic_cotangent_bound pc hm d (v-m) cost
  have kp' := kp M
  have km : 8 ≤ K M := by
    have : 4 ≤ (M:ℝ) := by exact_mod_cast pm
    unfold K;linarith
  have pos (j) (hj : j ∈ A) : 0 < |S M (v-b j)| :=
    pos_of_mul_pos_right (by linarith only [sep j hj] : 0<K M*|S M (v-b j)|) kp'.le
  refine ⟨prod_pos pos,?_⟩
  have id : Real.log (D M b m v)=U M b m v := Real.log_prod (fun j hj => (pos j hj).ne')
  have fix : U M CradleCard.N m (m:ℝ)=H M 0 := by simpa using CradleCard.grid hm 0
  have localBd (j) (hj : j ∈ A) :
      |(L M (v-b j)-L M ((m:ℝ)-j))-f j| ≤ 50000*B 1 (R M m j)+100/K M := by
    have e : v-b j-((m:ℝ)-j)=v-m-d j := by unfold d;ring
    have s : |v-b j-((m:ℝ)-j)| ≤ 2 := by
      rw [e];exact (abs_sub _ _).trans (by unfold d;linarith only [sv,sb j (mem_erase.mp hj).2])
    have a := CradleCircle.periodic_shift hm hj (sep j hj) s km
    rw [e] at a;exact a
  have card : (A.card:ℝ) ≤ K M := by
    have h : A.card ≤ (I M).card := card_le_card (erase_subset _ _)
    have z : (I M).card=2*M+1 := by rw [I,Int.card_Icc];omega
    rw [z] at h
    unfold K;exact_mod_cast h
  have total : |(U M b m v-U M CradleCard.N m m)-∑ j ∈ A, f j| ≤ 100100 := by
    unfold U
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum localBd)
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    have e := CradleCard.radial hm (show A ⊆ (I M).erase m from Subset.rfl) 1
    rw [Nat.cast_one,Real.log_one] at e
    have g : (A.card:ℝ)*(100/K M) ≤ 100 := by
      rw [←mul_div_assoc,div_le_iff₀ kp'];linarith only [card]
    linarith only [g,e]
  rw [id,←fix]
  rw [abs_le] at total upper ⊢
  constructor <;> linarith only [total.1,total.2,upper.1,upper.2]
