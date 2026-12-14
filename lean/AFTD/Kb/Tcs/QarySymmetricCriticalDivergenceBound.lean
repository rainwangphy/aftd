import AFTD.Prelude
import AFTD.Kb.Tcs.QarySymmetricCriticalBinaryBound
import AFTD.Kb.Tcs.QarySymmetricCriticalOrder
import AFTD.Kb.Tcs.JeffreysRenyiAdmissible
import AFTD.Kb.Tcs.JeffreysRenyiDiv
import AFTD.Kb.Tcs.QarySymmetricChannelApply
import AFTD.Kb.Tcs.RenyiDiv
import AFTD.Kb.Tcs.JeffreysErasedBinaryPowerContraction
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.V

/-!
# qary_symmetric_critical_divergence_bound

Topic: information   Node: 43e611ecfee6

Provenance: original. Related work: AFTD proof for OP-3413, arXiv:2612.13851, Conjecture 1 and Theorems 1–3. The paper gives binary reduction and strict excess above the threshold. This proves the missing upper bound for all admissible input pairs through the proposed critical order above one.

Let q≥3 be a natural number and v,u unequal positive reals such that v+(q−1)u=1. Let 1<p≤qary_symmetric_critical_order q v u. For every pair x,y of real-valued vectors indexed by Fin q satisfying jeffreys_renyi_admissible p x y, the order-p Jeffreys–Rényi divergence of their outputs under qary_symmetric_channel_apply q v u is at most ((v−u)²/(v+u)) times their input Jeffreys–Rényi divergence.
-/

theorem two_point_balance_of_zero_sums {α : Type} (s : Finset α) (ns : s.Nonempty)
    (f g : α → ℝ) (hf : ∑ i ∈ s, f i = 0) (hg : ∑ i ∈ s, g i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      a*f i+b*f j = 0 ∧ 0 ≤ a*g i+b*g j := by
  classical
  by_cases np : ∃ i ∈ s, 0 < f i
  · obtain ⟨k,hk,pk⟩ := np
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image (s.filter (fun i => 0 < f i))
      (fun i => g i/f i) ⟨k,Finset.mem_filter.mpr ⟨hk,pk⟩⟩
    obtain ⟨is,pi⟩ := Finset.mem_filter.mp hi
    have key : ∃ j ∈ s, f j < 0 ∧ f j*g i ≤ f i*g j ∨ f j = 0 ∧ 0 ≤ g j := by
      by_contra! h
      have cmp (j) (hj : j ∈ s) : f i*g j ≤ f j*g i := by
        rcases lt_trichotomy (f j) 0 with l|e|r
        · exact ((h j hj).1 l).le
        · have b := (h j hj).2 e
          rw [e,zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos pi.le b.le
        have a := (div_le_div_iff₀ r pi).mp (top j (Finset.mem_filter.mpr ⟨hj,r⟩))
        linarith only [a]
      have neg : ∃ j ∈ s, f j < 0 := by
        by_contra! bad
        exact (Finset.sum_pos' bad ⟨i,is,pi⟩).ne' hf
      obtain ⟨j,hj,n⟩ := neg
      have z := Finset.sum_lt_sum cmp ⟨j,hj,(h j hj).1 n⟩
      rw [← Finset.mul_sum,← Finset.sum_mul,hf,hg,zero_mul,mul_zero] at z
      exact lt_irrefl _ z
    obtain ⟨j,hj,t⟩ := key
    rcases t with ⟨n,b⟩|⟨e,r⟩
    · exact ⟨i,is,j,hj,-f j,f i,neg_pos.mpr n,pi,by ring,by linarith only [b]⟩
    exact ⟨j,hj,j,hj,1,1,one_pos,one_pos,by simp [e],by linarith⟩
  push Not at np
  have zero (i) (hi : i ∈ s) : f i = 0 := by
    by_contra h
    have t := Finset.sum_lt_sum np ⟨i,hi,lt_of_le_of_ne (np i hi) h⟩
    simp [hf] at t
  have pos : ∃ i ∈ s, 0 ≤ g i := by
    by_contra! bad
    exact (Finset.sum_neg bad ns).ne hg
  obtain ⟨i,hi,pi⟩ := pos
  exact ⟨i,hi,i,hi,1,1,one_pos,one_pos,by simp [zero i hi],by linarith⟩

namespace PowerLift
noncomputable section
open Real
set_option maxHeartbeats 1200000

def T (p x y : ℝ) := x^p*y^(1-p)
def L (p x y a b : ℝ) := T p x y*(p*(a/x)+(1-p)*(b/y))

lemma pos (p : ℝ) {x y : ℝ} (a : 0 < x) (b : 0 < y) : 0 < T p x y := by
  unfold T; positivity

lemma scale (p : ℝ) {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    T p (a*x) (b*y) = T p a b*T p x y := by
  unfold T; rw [Real.mul_rpow ha.le hx.le, Real.mul_rpow hb.le hy.le]; ring

lemma same (p : ℝ) {a : ℝ} (ha : 0 < a) : T p a a = a := by
  rw [T,← Real.rpow_add ha,show p+(1-p)=1 by ring,Real.rpow_one]

lemma rel (p : ℝ) {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    T p (a/x) (b/y) = T p a b/T p x y := by
  unfold T; rw [Real.div_rpow ha.le hx.le,Real.div_rpow hb.le hy.le]; ring

lemma cross (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    T p a b = b*(a/b)^p := by
  rw [T,Real.div_rpow ha.le hb.le,Real.rpow_sub hb,Real.rpow_one]
  ring

lemma support {p x y a b : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) : L p x y a b ≤ T p a b := by
  have ub := div_pos hb hy
  have ua := div_pos ha hx
  have h := one_add_mul_self_le_rpow_one_add
    (s:=a/x/(b/y)-1) (by linarith [(div_pos ua ub)]) hp
  rw [show 1+(a/x/(b/y)-1)=a/x/(b/y) by ring] at h
  rw [L,mul_comm,← le_div_iff₀ (pos p hx hy),← rel p hx hy ha hb,cross p ua ub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h ub.le)
  field_simp
  <;> exact le_of_eq (by ring)

lemma conc {c x y : ℝ} (hc : 0 ≤ c) (cu : c ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    T c x y ≤ c*x+(1-c)*y := by
  have h := rpow_one_add_le_one_add_mul_self (s:=x/y-1) (by linarith [div_pos hx hy]) hc cu
  rw [show 1+(x/y-1)=x/y by ring] at h
  rw [cross c hx hy]
  refine (mul_le_mul_of_nonneg_left h hy.le).trans ?_
  field_simp
  <;> exact le_of_eq (by ring)

lemma logT {p x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (T p x y) = p*log x+(1-p)*log y := by
  rw [T,Real.log_mul (by positivity) (by positivity),Real.log_rpow hx,Real.log_rpow hy]

lemma convert_score {c p x y A B a b : ℝ} (hc : 0 ≤ c) (cu : c ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (h : c*(a/A)+(1-c)*x ≤ b/B) :
    log B-c*log A ≤ log (b/T p x y)-c*log (a/T p x y) +
      (1-c)*(1-p)*(log y-log x) := by
  have t := Real.log_le_log (pos c (div_pos ha hA) hx) ((conc hc cu (div_pos ha hA) hx).trans h)
  rw [logT (div_pos ha hA) hx, log_div ha.ne' hA.ne',log_div hb.ne' hB.ne'] at t
  rw [log_div hb.ne' (pos p hx hy).ne',log_div ha.ne' (pos p hx hy).ne',logT hx hy]
  linarith only [t]

end
end PowerLift

namespace PowerLift
noncomputable section
open Real Finset
set_option maxHeartbeats 1400000

variable {α : Type} [Fintype α]

def out (W : α → α → ℝ) (x : α → ℝ) (k : α) := ∑ i, x i * W i k
def S (p : ℝ) (x y : α → ℝ) := ∑ i, T p (x i) (y i)

def price (p : ℝ) (W : α → α → ℝ) (x y : α → ℝ) (i : α) :=
  ∑ k, L p (out W x k) (out W y k) (x i * W i k) (y i * W i k)

def score (p c : ℝ) (W : α → α → ℝ) (x y : α → ℝ) (i : α) :=
  price p W x y i / S p (out W x) (out W y) -
  c*(T p (x i) (y i)/S p x y) - (1-c)*x i

lemma some_pos {f : α → ℝ} (h : 0 < ∑ i, f i) : ∃ i ∈ Finset.univ, 0 < f i := by
  by_contra! g
  exact h.not_ge (Finset.sum_nonpos g)

lemma output_pos {W : α → α → ℝ} (hw : ∀ i j, 0 < W i j)
    {x : α → ℝ} (nx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) (k : α) : 0 < out W x k := by
  obtain ⟨i,_,hi⟩ := some_pos (show 0 < ∑ i, x i by rw [sx]; norm_num)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (nx j) (hw j k).le)
    ⟨i,mem_univ _,mul_pos hi (hw i k)⟩

lemma sum_price (p : ℝ) (W : α → α → ℝ) (x y : α → ℝ)
    (ox : ∀ k, 0 < out W x k) (oy : ∀ k, 0 < out W y k) :
    ∑ i, price p W x y i = S p (out W x) (out W y) := by
  unfold price S
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  unfold L
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div]
  change _ * (p*(out W x k / out W x k)+(1-p)*(out W y k / out W y k)) = _
  rw [div_self (ox k).ne',div_self (oy k).ne']
  ring

lemma zero_sum (p c : ℝ) (W : α → α → ℝ) (x y : α → ℝ) (s : Finset α)
    (px : ∑ i, x i = 1) (off : ∀ i, i ∉ s → x i = 0 ∧ y i = 0) (hp : 1 < p)
    (ox : ∀ k, 0 < out W x k) (oy : ∀ k, 0 < out W y k)
    (A : 0 < S p x y) (B : 0 < S p (out W x) (out W y)) :
    ∑ i ∈ s, score p c W x y i = 0 := by
  rw [sum_subset (subset_univ s) (f:=score p c W x y) (by
    intro i _ hi
    obtain ⟨a,b⟩ := off i hi
    simp [score,price,L,T,a,b,Real.zero_rpow (show p ≠ 0 by linarith)])]
  unfold score
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_price p W x y ox oy,← mul_sum,← sum_div,
    ← mul_sum,px,div_self B.ne',show (∑ i, T p (x i) (y i)) = S p x y from rfl,div_self A.ne']
  ring

def mix (W : α → α → ℝ) (i j : α) (a b : ℝ) (k : α) := a*W i k + b*W j k

lemma mix_bound {p : ℝ} (hp : 1 < p) {W : α → α → ℝ} (hw : ∀ i j, 0 < W i j)
    {x y : α → ℝ} (ox : ∀ k, 0 < out W x k) (oy : ∀ k, 0 < out W y k)
    {i j : α} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (xi : 0 < x i) (xj : 0 < x j) (yi : 0 < y i) (yj : 0 < y j) :
    a*price p W x y i + b*price p W x y j ≤
    S p (mix W i j (a*x i) (b*x j)) (mix W i j (a*y i) (b*y j)) := by
  unfold price S
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h := hw i k
  have g := hw j k
  unfold mix
  refine le_trans (le_of_eq ?_) (support hp.le (ox k) (oy k) (by positivity) (by positivity))
  unfold L
  ring

end
end PowerLift

namespace PowerLift
noncomputable section
open Real Finset
set_option maxHeartbeats 1800000

variable {α : Type} [Fintype α]

def gap (p c : ℝ) (W : α → α → ℝ) (x y : α → ℝ) :=
  log (S p (out W x) (out W y)) - c*log (S p x y)

def risk (p c : ℝ) (W : α → α → ℝ) (i j : α) (a b e f : ℝ) :=
  log (S p (mix W i j a b) (mix W i j e f)) - c*log (T p a e + T p b f)

lemma selected {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (cu : c ≤ 1)
    {W : α → α → ℝ} (hw : ∀ i j, 0 < W i j)
    {x y : α → ℝ} (ox : ∀ k, 0 < out W x k) (oy : ∀ k, 0 < out W y k)
    (A : 0 < S p x y) (B : 0 < S p (out W x) (out W y))
    {i j : α} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (xi : 0 < x i) (xj : 0 < x j) (yi : 0 < y i) (yj : 0 < y j)
    (sc : 0 ≤ a*score p c W x y i + b*score p c W x y j) :
    let X := a*x i+b*x j
    let Y := a*y i+b*y j
    gap p c W x y ≤ risk p c W i j (a*x i/X) (b*x j/X) (a*y i/Y) (b*y j/Y) +
      (1-c)*(1-p)*(log Y-log X) := by
  let X := a*x i+b*x j
  let Y := a*y i+b*y j
  let U := mix W i j (a*x i) (b*x j)
  let V := mix W i j (a*y i) (b*y j)
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hU (k : α) : 0 < U k := by
    have r := hw i k
    have s := hw j k
    unfold U mix
    positivity
  have hV (k : α) : 0 < V k := by
    have r := hw i k
    have s := hw j k
    unfold V mix
    positivity
  have hsum : 0 < S p U V := Finset.sum_pos (fun k _ => pos p (hU k) (hV k))
    ⟨i, Finset.mem_univ _⟩
  have hi := pos p (mul_pos ha xi) (mul_pos ha yi)
  have hj := pos p (mul_pos hb xj) (mul_pos hb yj)
  have q : c*((T p (a*x i) (a*y i)+T p (b*x j) (b*y j))/S p x y)+(1-c)*X ≤
      S p U V / S p (out W x) (out W y) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (mix_bound hp hw ox oy ha hb xi xj yi yj) B.le)
    rw [scale p ha ha xi yi,scale p hb hb xj yj,same p ha,same p hb]
    unfold X
    unfold score at sc
    simp only [div_eq_mul_inv] at sc ⊢
    linarith only [sc]
  have z := convert_score (p:=p) hc cu hX hY A B (add_pos hi hj) hsum q
  have e : S p U V/T p X Y =
      S p (mix W i j (a*x i/X) (b*x j/X)) (mix W i j (a*y i/Y) (b*y j/Y)) := by
    unfold S
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← rel p hX hY (hU k) (hV k)]
    unfold U V mix
    congr 1 <;> ring
  rw [e,add_div,← rel p hX hY (mul_pos ha xi) (mul_pos ha yi),
    ← rel p hX hY (mul_pos hb xj) (mul_pos hb yj)] at z
  exact z

lemma reduce {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (cu : c ≤ 1)
    {W : α → α → ℝ} (hw : ∀ i j, 0 < W i j)
    {x y : α → ℝ} (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) (eq : ∀ i, 0 < x i ↔ 0 < y i)
    (bin : ∀ (i j : α) (a b d e : ℝ), 0 < a → 0 < b → 0 < d → 0 < e →
      a+b=1 → d+e=1 → risk p c W i j a b d e + risk p c W i j d e a b ≤ 0) :
    gap p c W x y + gap p c W y x ≤ 0 := by
  classical
  let s := Finset.univ.filter fun i => 0 < x i
  have mem (i) : i ∈ s ↔ 0 < x i := by simp [s]
  obtain ⟨k,_,hk⟩ := some_pos (show 0 < ∑ i, x i by rw [sx]; norm_num)
  have n : s.Nonempty := ⟨k,(mem k).mpr hk⟩
  have off (i) (hi : i ∉ s) : x i = 0 ∧ y i = 0 :=
    ⟨le_antisymm (not_lt.mp (mt (mem i).mpr hi)) (nx i),
     le_antisymm (not_lt.mp (mt (fun hy => (mem i).mpr ((eq i).mpr hy)) hi)) (ny i)⟩
  have ox := output_pos hw nx sx
  have oy := output_pos hw ny sy
  have f (u v : α → ℝ) (nu : ∀ i, 0 ≤ u i) (nv : ∀ i, 0 ≤ v i) (u0 : 0 < u k) (v0 : 0 < v k) :
      0 < S p u v := by
    apply Finset.sum_pos' _ ⟨k,mem_univ _,pos p u0 v0⟩
    intro i _
    exact mul_nonneg (Real.rpow_nonneg (nu _) _) (Real.rpow_nonneg (nv _) _)
  have ky := (eq k).mp hk
  have A := f x y nx ny hk ky
  have A' := f y x ny nx ky hk
  have B := f _ _ (fun k => (ox k).le) (fun k => (oy k).le) (ox k) (oy k)
  have B' := f _ _ (fun k => (oy k).le) (fun k => (ox k).le) (oy k) (ox k)
  have z := zero_sum p c W x y s sx off hp ox oy A B
  have z' := zero_sum p c W y x s sy (fun i hi => (off i hi).symm) hp oy ox A' B'
  obtain ⟨i,hi,j,hj,a,b,ha,hb,l,r⟩ := two_point_balance_of_zero_sums s n _ _ z z'
  have xi := (mem i).mp hi
  have xj := (mem j).mp hj
  have yi := (eq i).mp xi
  have yj := (eq j).mp xj
  have t := selected hp hc cu hw ox oy A B ha hb xi xj yi yj l.ge
  have u := selected hp hc cu hw oy ox A' B' ha hb yi yj xi xj r
  have e := bin i j (a*x i/(a*x i+b*x j)) (b*x j/(a*x i+b*x j))
    (a*y i/(a*y i+b*y j)) (b*y j/(a*y i+b*y j))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [← add_div,div_self (by positivity)]) (by rw [← add_div,div_self (by positivity)])
  dsimp only at t u
  linarith only [e,t,u]

end
end PowerLift

namespace PowerLift
noncomputable section
open Finset Real
set_option maxHeartbeats 1800000

def channel {q : ℕ} (v u : ℝ) (i j : Fin q) := if i=j then v else u

lemma row {q : ℕ} {v u : ℝ} (hs : v+((q:ℝ)-1)*u=1) (i : Fin q) :
    ∑ j, channel v u i j = 1 := by
  have eq (j : Fin q) : channel v u i j = (if i=j then v-u else 0) + u := by
    unfold channel
    split <;> ring
  simp only [eq,sum_add_distrib,Finset.sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

lemma pairS {q : ℕ} {v u : ℝ} (p : ℝ) (hu : 0 < u)
    (hs : v+((q:ℝ)-1)*u=1) (i j : Fin q) (ij : i ≠ j)
    (a b d e : ℝ) (ab : a+b=1) (de : d+e=1) :
    S p (mix (channel v u) i j a b) (mix (channel v u) i j d e) =
    1-(v+u)+(T p (a*v+b*u) (d*v+e*u) + T p (a*u+b*v) (d*u+e*v)) := by
  let f := T p (a*v+b*u) (d*v+e*u)
  let g := T p (a*u+b*v) (d*u+e*v)
  have eq (k : Fin q) : T p (mix (channel v u) i j a b k) (mix (channel v u) i j d e k) =
      (if i=k then f-u else 0) + (if j=k then g-u else 0) + u := by
    by_cases h : i=k
    · subst k; simp [mix,channel,f,ij.symm]
    by_cases t : j=k
    · subst k; simp [mix,channel,g,ij]
    simp only [mix,channel,if_neg h,if_neg t,← add_mul,ab,de,one_mul,same p hu,zero_add]
  unfold S
  simp only [eq,sum_add_distrib,Finset.sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold f g
  linarith

lemma diagonal {q : ℕ} {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    (p : ℝ) (i j : Fin q) (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (ab : a+b=1) :
    S p (mix (channel v u) i j a b) (mix (channel v u) i j a b) = 1 := by
  have h (k : Fin q) : 0 < mix (channel v u) i j a b k := by
    have w (x : Fin q) : 0 < channel v u x k := by unfold channel; split <;> assumption
    exact add_pos (mul_pos pa (w i)) (mul_pos pb (w j))
  unfold S
  simp only [same p (h _)]
  unfold mix
  rw [sum_add_distrib,← mul_sum,← mul_sum,row hs,row hs,mul_one,mul_one,ab]

lemma inputOne {p a b d e : ℝ} (hp : 1 < p) (pa : 0 < a) (pb : 0 < b)
    (pd : 0 < d) (pe : 0 < e) (ab : a+b=1) (de : d+e=1) :
    1 ≤ T p a d+T p b e := by
  have f := support hp.le one_pos one_pos pa pd
  have g := support hp.le one_pos one_pos pb pe
  simp only [L,same p one_pos,div_one] at f g
  linarith only [f,g,ab,de,congrArg (fun x => p*x) ab,congrArg (fun x => p*x) de]

lemma bias {a b v u : ℝ} (hs : 0 < v+u) (ab : a+b=1) :
    a*v+b*u = (v+u)*((1+(v-u)/(v+u)*(a-b))/2) ∧
    a*u+b*v = (v+u)*((1-(v-u)/(v+u)*(a-b))/2) := by
  have z : b=1-a := by linarith
  rw [z]
  constructor <;> field_simp <;> ring

lemma asBias {q : ℕ} {v u : ℝ} (p c : ℝ) (hv : 0 < v) (hu : 0 < u)
    (hs : v+((q:ℝ)-1)*u=1) (i j : Fin q) (ij : i ≠ j)
    {a b d e : ℝ} (pa : 0 < a) (pb : 0 < b) (pd : 0 < d) (pe : 0 < e) (ab : a+b=1) (de : d+e=1) :
    let r := (v-u)/(v+u)
    risk p c (channel v u) i j a b d e =
    log (1-(v+u)+(v+u)*ErasedBinary.pair p (r*(a-b)) (r*(d-e))) -
    c*log (ErasedBinary.pair p (a-b) (d-e)) := by
  let r := (v-u)/(v+u)
  have h := add_pos hv hu
  have g := bias h ab
  have f := bias h de
  have p1 : 0 < (1+r*(a-b))/2 := pos_of_mul_pos_right (g.1 ▸
    (show 0 < a*v+b*u by positivity)) h.le
  have p2 : 0 < (1-r*(a-b))/2 := pos_of_mul_pos_right (g.2 ▸
    (show 0 < a*u+b*v by positivity)) h.le
  have p3 : 0 < (1+r*(d-e))/2 := pos_of_mul_pos_right (f.1 ▸
    (show 0 < d*v+e*u by positivity)) h.le
  have p4 : 0 < (1-r*(d-e))/2 := pos_of_mul_pos_right (f.2 ▸
    (show 0 < d*u+e*v by positivity)) h.le
  dsimp only
  rw [risk,pairS p hu hs i j ij a b d e ab de,g.1,g.2,f.1,f.2,
    scale p h h p1 p3, scale p h h p2 p4,same p h,← mul_add]
  unfold ErasedBinary.pair T
  rw [show (1+(a-b))/2=a by linarith,show (1-(a-b))/2=b by linarith,
    show (1+(d-e))/2=d by linarith,show (1-(d-e))/2=e by linarith]

end
end PowerLift

namespace PowerLift
noncomputable section
open Real Finset
set_option maxHeartbeats 2000000

lemma upper {q : ℕ} (hq : 3 ≤ q) {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) {p : ℝ} (hp : 1 < p)
    (hc : p ≤ qary_symmetric_critical_order q v u) (x y : Fin q → ℝ)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) (eq : ∀ i, 0 < x i ↔ 0 < y i) :
    gap p ((v-u)^2/(v+u)) (channel v u) x y + gap p ((v-u)^2/(v+u)) (channel v u) y x ≤ 0 := by
  let c := (v-u)^2/(v+u)
  have c0 : 0 ≤ c := by unfold c; positivity
  have h : v+u < 1 := by
    have q3 : (3:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have c1 : c ≤ 1 := by
    apply (div_le_one (add_pos hv hu)).mpr
    nlinarith [mul_pos hv hu, mul_lt_mul_of_pos_left h (add_pos hv hu)]
  have w (i j : Fin q) : 0 < channel v u i j := by unfold channel; split <;> assumption
  apply reduce hp c0 c1 w nx ny sx sy eq
  intro i j a b d e pa pb pd pe ab de
  by_cases ij : i=j
  · subst j
    have m (x y : ℝ) (xy : x+y=1) : mix (channel v u) i i x y = channel v u i := by
      funext k; rw [mix,← add_mul,xy,one_mul]
    have z := diagonal hv hu hsum p i i a b pa pb ab
    rw [m _ _ ab] at z
    rw [risk,risk,m _ _ ab,m _ _ de,z,log_one]
    exact add_nonpos (sub_nonpos.mpr (mul_nonneg c0 (log_nonneg (inputOne hp pa pb pd pe ab de))))
      (sub_nonpos.mpr (mul_nonneg c0 (log_nonneg (inputOne hp pd pe pa pb de ab))))
  by_cases ae : a-b=d-e
  · obtain ⟨rfl,rfl⟩ : a=d ∧ b=e := by constructor <;> linarith
    rw [risk,diagonal hv hu hsum p i j a b pa pb ab,same p pa,same p pb,ab,log_one]
    simp
  have z := qary_symmetric_critical_binary_bound q hq v u hv hu hne hsum p hp hc (a-b) (d-e)
    (by linarith) (by linarith) (by linarith) (by linarith) ae
  rw [asBias p c hv hu hsum i j ij pa pb pd pe ab de,asBias p c hv hu hsum i j ij pd pe pa pb de ab]
  unfold c ErasedBinary.pair
  dsimp only at z
  linarith only [z]

end
end PowerLift

theorem qary_symmetric_critical_divergence_bound
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (p : ℝ) (hp : 1 < p)
    (hc : p ≤ qary_symmetric_critical_order q v u) (x y : Fin q → ℝ)
    (hadm : jeffreys_renyi_admissible p x y) :
    jeffreys_renyi_div p (qary_symmetric_channel_apply q v u x)
      (qary_symmetric_channel_apply q v u y) ≤
    ((v-u)^2/(v+u)) * jeffreys_renyi_div p x y := by
  obtain ⟨⟨nx,sx⟩,⟨ny,sy⟩,_,h⟩ := hadm
  rw [if_neg (by linarith : ¬ p < 1)] at h
  have z := PowerLift.upper hq hv hu hne hsum hp hc x y nx ny sx sy h
  unfold PowerLift.gap PowerLift.S PowerLift.T PowerLift.out PowerLift.channel at z
  unfold jeffreys_renyi_div renyi_div qary_symmetric_channel_apply
  linarith only [mul_nonneg_of_nonpos_of_nonpos (show -(1/(p-1)) ≤ 0 by
    have := sub_pos.mpr hp; exact neg_nonpos.mpr (by positivity)) z]
