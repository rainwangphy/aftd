import AFTD.Prelude

/-!
# condorcet_rank_universal_shared_reply

Topic: social_choice   Node: 06ddd38559b1

Provenance: original. Related work: OP-4157, IN-2651. Studying simultaneous rank replies to four candidates. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/reserve.md.

Let n and k be natural numbers, u>0 with n u = 1 and k u = .499. Suppose the n real masses p indexed from 0 to n−1 are nonnegative, nondecreasing, sum to one, have sum below each cutoff i≤n at least (iu)^4 and have sum below k at most .165. There exists one nonnegative joint mass matrix J with row sums p, column sums u, zero entries when the column exceeds the row, and diagonal sum at least .501. For every cutoff a≤n and every function f with values in [0,1] on the rows such that the p-weighted sum is at least (au)^3 and the p-weighted sum below a is at least (au)^6, the sum of J entries multiplied by their row weights f over columns below a is at least au−.499.
-/

open Finset
namespace RankReserve
set_option maxHeartbeats 1200000
noncomputable section

lemma tan {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (r : ℝ) (hr : 0 < r) :
    r^d * (1 + (d:ℝ) * (x/r-1)) ≤ x^d := by
  have h := one_add_mul_sub_le_pow (a:=x/r)
    (le_trans (show (-1:ℝ) ≤ 0 by norm_num) (div_nonneg hx hr.le)) d
  have e := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le d)
  rwa [div_pow,mul_div_cancel₀ _ (pow_ne_zero d hr.ne')] at e

def B (x : ℝ) := 2/5*x^3+3/5*x^6
def L (x z : ℝ) := 2/5*(z^3+3*z^2*(x-z))+3/5*(z^6+6*z^5*(x-z))
def price (s t r z : ℝ) :=
  (1-3/5*r)*s^4+3/5*r*t^4-s-t+2+L (r*s+(1-r)*t) z

lemma linear {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) : L x z ≤ B x := by
  have a := tan hx 3 z hz
  have b := tan hx 6 z hz
  field_simp at a b
  norm_num at a b
  unfold B L
  linarith only [a,b]

lemma interp {s t z a r b : ℝ} (ha : a ≤ r) (hb : r ≤ b) (ab : a < b)
    (l : 1002/1000 ≤ price s t a z) (u : 1002/1000 ≤ price s t b z) :
    1002/1000 ≤ price s t r z := by
  have e : (b-a)*price s t r z =
      (b-r)*price s t a z+(r-a)*price s t b z := by unfold price L; ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ha)]

lemma fourth {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (pn : 0<n) :
    4*(n/1000:ℝ)^3*x - 3*(n/1000:ℝ)^4 ≤ x^4 := by
  have e := tan hx 4 (n/1000) (by positivity)
  field_simp at e
  norm_num at e
  linarith

lemma band {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1002/1000 ≤ (1-3/5*r)*s^4+3/5*r*t^4-s-t+2+B (r*s+(1-r)*t) := by
  have x : 0 ≤ r*s+(1-r)*t :=
    add_nonneg (mul_nonneg hr hs) (mul_nonneg (sub_nonneg.mpr hr') ht)
  rcases le_total r (7/10) with e|e
  · refine le_trans (b:=price s t r (65/100)) ?_ (add_le_add le_rfl (linear x (by norm_num)))
    apply interp hr e (by norm_num)
    · have a := fourth hs 629 (by norm_num)
      have b := fourth hs 631 (by norm_num)
      unfold price L
      norm_num at *
      linarith only [h1,a,b]
    · have a := fourth hs 533 (by norm_num)
      have b := fourth hs 535 (by norm_num)
      have c := fourth ht 754 (by norm_num)
      have d := fourth ht 756 (by norm_num)
      unfold price L
      norm_num at *
      linarith only [a,b,c,d]
  · refine le_trans (b:=price s t r (60/100)) ?_ (add_le_add le_rfl (linear x (by norm_num)))
    apply interp e hr' (by norm_num)
    · have a := fourth hs 599 (by norm_num)
      have b := fourth hs 601 (by norm_num)
      have c := fourth ht 775 (by norm_num)
      have d := fourth ht 777 (by norm_num)
      unfold price L
      norm_num at *
      linarith only [a,b,c,d]
    · have a := fourth hs 564 (by norm_num)
      have b := fourth hs 566 (by norm_num)
      have c := fourth ht 746 (by norm_num)
      have d := fourth ht 748 (by norm_num)
      unfold price L
      norm_num at *
      linarith only [a,b,c,d]

lemma free {x : ℝ} (hx : 0 ≤ x) : x-499/1000 ≤ B x := by
  have a := linear hx (show (0:ℝ)<65/100 by norm_num)
  have b := linear hx (show (0:ℝ)<67/100 by norm_num)
  unfold L at a b
  linarith only [a,b]

lemma one {x : ℝ} (hx : 0 ≤ x) : x-499/1000 ≤ x^4 := by
  have a := fourth hx 629 (by norm_num)
  have b := fourth hx 631 (by norm_num)
  norm_num at a b
  linarith

lemma chord {s x t g h k : ℝ} (hs : 0 ≤ s) (sx : s ≤ x) (xt : x ≤ t)
    (ht : t ≤ 1) (gs : s^4 ≤ g) (kt : t^4 ≤ k) (_gh : g ≤ h) (hk : h ≤ k)
    (eq : s=t → g=k) (cv : (h-g)*(t-x) ≤ (k-h)*(x-s)) :
    1002/1000 ≤ g-s+3/5*(k-h)+2-t+B x := by
  rcases eq_or_lt_of_le (sx.trans xt) with e|e
  · have a := eq e
    have b : x=t := by linarith
    rw [← b] at e
    subst x
    subst t
    have v := band hs hs ht le_rfl zero_le_one
    norm_num at v
    linarith
  let r := (t-x)/(t-s)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr xt) (sub_nonneg.mpr e.le)
  have hr' : r ≤ 1 := (div_le_one (sub_pos.mpr e)).mpr (by linarith)
  have er : r*(t-s)=t-x := div_mul_cancel₀ _ (sub_pos.mpr e).ne'
  have ex : r*s+(1-r)*t=x := by linarith
  have v := band hs (hs.trans e.le) ht hr hr'
  rw [ex] at v
  have i : r*(k-g) ≤ k-h := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
    rw [← mul_assoc, mul_comm _ r,er]
    linarith
  linarith only [v,i,mul_le_mul_of_nonneg_left gs (show 0 ≤ 1-3/5*r by linarith),
    mul_le_mul_of_nonneg_left kt (show 0 ≤ 3/5*r by positivity)]
end
end RankReserve
open Finset
namespace RankReserve
noncomputable section
set_option maxHeartbeats 1600000

def S (p : ℕ → ℝ) (a : ℕ) := ∑ i ∈ range a, p i
def clip (p : ℕ → ℝ) (u c : ℝ) (i : ℕ) := min (c*p i) u
def D (p : ℕ → ℝ) (u : ℝ) := clip p u 1
def E (p : ℕ → ℝ) (u : ℝ) := clip p u (3/5)
def Increasing (p : ℕ → ℝ) (n : ℕ) := ∀ i j, i ≤ j → j < n → p i ≤ p j

variable {n a b k s t : ℕ} {p : ℕ → ℝ} {u : ℝ}
lemma step (p : ℕ → ℝ) (i : ℕ) : S p (i+1)=S p i+p i := sum_range_succ _ _
lemma splitAt (p : ℕ → ℝ) (ab : a ≤ b) :
    S p b = S p a+∑ i ∈ Ico a b, p i := (sum_range_add_sum_Ico _ ab).symm

lemma rise (hp : ∀ i < n, 0 ≤ p i) (ab : a ≤ b) (bn : b ≤ n) :
    S p a ≤ S p b := by
  rw [splitAt p ab]
  exact le_add_of_nonneg_right (sum_nonneg (fun i hi => hp i ((mem_Ico.mp hi).2.trans_le bn)))

lemma csum (u : ℝ) (ab : a ≤ b) : (∑ _i ∈ Ico a b, u) = b*u-a*u := by
  simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub ab,sub_mul]

lemma slope (inc : Increasing p n) (sa : s ≤ a) (at' : a ≤ t) (tn : t ≤ n) (u : ℝ)
    (hu : 0 ≤ u) :
    (S p a-S p s)*(t*u-a*u) ≤ (S p t-S p a)*(a*u-s*u) := by
  by_cases e : a=t
  · simp [e]
  have an : a<n := lt_of_lt_of_le (lt_of_le_of_ne at' e) tn
  have l : S p a-S p s ≤ a*p a-s*p a := by
    rw [splitAt p sa,add_sub_cancel_left,← csum _ sa]
    exact sum_le_sum fun i hi => inc i a (mem_Ico.mp hi).2.le an
  have r : t*p a-a*p a ≤ S p t-S p a := by
    rw [splitAt p at',add_sub_cancel_left,← csum _ at']
    exact sum_le_sum fun i hi => inc a i (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans_le tn)
  have x := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr at') hu))
  have y := mul_le_mul_of_nonneg_right r (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sa) hu))
  linarith only [x,y]

lemma clipped (inc : Increasing p n) (u : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ab : a ≤ b) (bn : b ≤ n) :
    ∃ d, a ≤ d ∧ d ≤ b ∧ S (clip p u c) b-S (clip p u c) a =
      c*(S p d-S p a)+(b*u-d*u) := by
  induction b, ab using Nat.le_induction with
  | base => exact ⟨a,le_rfl,le_rfl,by ring⟩
  | succ b ab ih =>
    rcases le_total u (c*p b) with h|h
    · obtain ⟨d,ad,db,e⟩ := ih (by omega)
      refine ⟨d,ad,by omega,?_⟩
      rw [step,show clip p u c b = u from min_eq_right h,Nat.cast_add,Nat.cast_one]
      linarith
    refine ⟨b+1,by omega,le_rfl,?_⟩
    rw [splitAt _ (show a ≤ b+1 by omega),add_sub_cancel_left,
        splitAt p (show a ≤ b+1 by omega),add_sub_cancel_left,sub_self,add_zero,mul_sum]
    apply sum_congr rfl
    intro i hi
    exact min_eq_left ((mul_le_mul_of_nonneg_left (inc i b (by
      have := mem_Ico.mp hi; omega) (by omega)) hc).trans h)

lemma capacity (hp : ∀ i < n, 0 ≤ p i) (inc : Increasing p n)
    (hu : 0 < u) (tot : n*u=1) (pw : ∀ i ≤ n, (i*u)^4 ≤ S p i) (an : a ≤ n) :
    1002/1000 ≤ S (D p u) a + (S (E p u) n-S (E p u) a) + 1-a*u+B (a*u) := by
  obtain ⟨s,_,sa,ls⟩ := clipped inc u zero_le_one (Nat.zero_le a) an
  obtain ⟨t,at',tn,rt⟩ := clipped inc u (show (0:ℝ)≤3/5 by norm_num) an le_rfl
  have e := chord (s:=s*u) (x:=a*u) (t:=t*u) (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sa) hu.le)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr at') hu.le)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tn) hu.le).trans tot.le)
    (pw s (sa.trans an)) (pw t tn) (rise hp sa an) (rise hp at' tn)
    (fun h => by have q : s=t := Nat.cast_injective (mul_right_cancel₀ hu.ne' h); rw [q])
    (slope inc sa at' tn u hu.le)
  simp only [show ∀ f, S f 0 = 0 by simp [S],sub_zero,one_mul] at ls
  unfold D E
  linarith only [tot,ls,rt,e]

lemma full (inc : Increasing p n) (hu : 0 < u) (tot : n*u=1)
    (pw : ∀ i ≤ n, (i*u)^4 ≤ S p i) : 501/1000 ≤ S (D p u) n := by
  obtain ⟨s,_,sn,h⟩ := clipped inc u zero_le_one (Nat.zero_le n) le_rfl
  simp only [show ∀ f, S f 0 = 0 by simp [S],sub_zero,one_mul] at h
  unfold D
  linarith only [one (show 0 ≤ s*u by positivity),pw s sn,h,tot]
end
end RankReserve
open Finset
namespace RankReserve
noncomputable section
set_option maxHeartbeats 1200000
variable {n a k : ℕ} {p : ℕ → ℝ} {u : ℝ}

def Plan (n k : ℕ) (p : ℕ → ℝ) (u : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ i < n, E p u i ≤ w i ∧ w i ≤ D p u i) ∧
  (∀ i < k, w i = D p u i) ∧
  501/1000 ≤ S w n ∧
  ∀ a, k ≤ a → a ≤ n →
    (S w n-S w a)-(S (E p u) n-S (E p u) a) ≤ B (a*u)+499/1000-a*u

lemma plan (hp : ∀ i < n, 0 ≤ p i) (inc : Increasing p n)
    (hu : 0 < u) (tot : n*u=1) (pw : ∀ i ≤ n, (i*u)^4 ≤ S p i) (kn : k ≤ n) :
    ∃ w, Plan n k p u w := by
  let R := fun i => S (D p u) i-S (E p u) i
  have incR : ∀ i j, i ≤ j → j ≤ n → R i ≤ R j := by
    intro i j ij jn
    have e : ∀ l < n, E p u l ≤ D p u l := by
      intro l h
      unfold D E clip
      exact min_le_min (by linarith [hp l h]) le_rfl
    unfold R
    rw [splitAt _ ij,splitAt (E p u) ij]
    have q : (∑ l ∈ Ico i j, E p u l) ≤ ∑ l ∈ Ico i j, D p u l :=
      sum_le_sum fun l hl => e l ((mem_Ico.mp hl).2.trans_le jn)
    linarith
  let K := max (R k) (501/1000-S (E p u) n)
  let f := fun i => min (R i) K
  let w := fun i => E p u i + (f (i+1)-f i)
  have h : ∀ i, S w i = S (E p u) i + f i := by
    intro i
    induction i with
    | zero =>
      have q : R 0 ≤ K := (incR 0 k (Nat.zero_le _) kn).trans (le_max_left ..)
      simp [S,show f 0=R 0 from min_eq_left q,show R 0=0 by simp [R,S]]
    | succ i ih =>
      rw [step,step,ih]
      unfold w
      ring
  have diff : ∀ i, R (i+1) = R i+D p u i-E p u i := by
    intro i
    unfold R
    rw [step,step]
    ring
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i hi
    have e := incR i (i+1) (by omega) hi
    have a : f i ≤ f (i+1) := min_le_min e le_rfl
    have b : f (i+1)-f i ≤ R (i+1)-R i := by
      unfold f
      rcases le_total (R i) K with c|c
      · rw [min_eq_left c]
        linarith [min_le_left (R (i+1)) K]
      rw [min_eq_right c,min_eq_right (c.trans e)]
      linarith
    unfold w
    constructor <;> linarith only [a,b,diff i]
  · intro i hi
    have q := (incR (i+1) k hi kn).trans (le_max_left (R k) (501/1000-S (E p u) n))
    have v : R i ≤ K := (incR i (i+1) (by omega) (by omega)).trans q
    unfold w f
    rw [min_eq_left q,min_eq_left v,diff i]
    ring
  · rw [h,← sub_le_iff_le_add']
    apply le_min
    · unfold R
      linarith [full inc hu tot pw]
    exact le_max_right ..
  · intro a ka an
    rw [h,h]
    have b := free (show 0 ≤ a*u by positivity)
    have f₁ : f n ≤ K := min_le_right .. 
    rcases le_total K (R a) with e|e
    · rw [show f a=K from min_eq_right e]
      linarith
    rw [show f a=R a from min_eq_left e]
    rcases le_total (501/1000-S (E p u) n) (R k) with o|o
    · have l : K=R k := max_eq_left o
      linarith only [l,incR k a ka an,b,f₁]
    have l : K=501/1000-S (E p u) n := max_eq_right o
    unfold R at *
    linarith only [l,f₁,capacity hp inc hu tot pw an]

lemma bounds {w : ℕ → ℝ} (h : Plan n k p u w) (hp : ∀ i < n, 0 ≤ p i) (hu : 0<u)
    {i : ℕ} (hi : i < n) : 0 ≤ w i ∧ w i ≤ p i ∧ w i ≤ u ∧ min (3/5*p i) u ≤ w i := by
  obtain ⟨l,r⟩ := h.1 i hi
  unfold D E clip at *
  rw [one_mul] at r
  exact ⟨(le_min (by have := hp i hi; positivity) hu.le).trans l,
    (le_min_iff.mp r).1,(le_min_iff.mp r).2,l⟩

end
end RankReserve
open Finset
namespace RankReserve
noncomputable section
set_option maxHeartbeats 1400000
variable {n a k : ℕ} {p w : ℕ → ℝ} {u : ℝ}

lemma flow {x y : ℕ → ℝ} (xp : ∀ i < n, 0 ≤ x i) (yp : ∀ i < n, 0 ≤ y i)
    (eq : S x n = S y n) :
    ∃ J : ℕ → ℕ → ℝ,
      (∀ i < n, S (J i) n=x i) ∧ (∀ j < n, (∑ i ∈ range n, J i j)=y j) ∧
      ∀ i < n, ∀ j < n, 0 ≤ J i j ∧ (0 < J i j → 0 < x i ∧ 0 < y j) := by
  have b : ∀ i<n, x i ≤ S x n := fun i hi =>
    single_le_sum (f:=x) (fun l hl => xp l (mem_range.mp hl)) (mem_range.mpr hi)
  have c : ∀ i<n, y i ≤ S y n := fun i hi =>
    single_le_sum (f:=y) (fun l hl => yp l (mem_range.mp hl)) (mem_range.mpr hi)
  by_cases pos : 0<S x n
  · refine ⟨fun i j => x i*y j/S x n,?_,?_,?_⟩
    · intro i hi
      change (∑ j ∈ range n, x i*y j/S x n)=x i
      rw [← sum_div,← mul_sum,show ∑ j ∈ range n, y j = S x n from eq.symm,
        mul_div_cancel_right₀ _ pos.ne']
    · intro j hj
      rw [← sum_div,← sum_mul,show ∑ i ∈ range n, x i = S x n from rfl,
        mul_div_cancel_left₀ _ pos.ne']
    intro i hi j hj
    have ix := xp i hi
    have jy := yp j hj
    refine ⟨by positivity,fun h => ⟨ix.lt_of_ne ?_,jy.lt_of_ne ?_⟩⟩
    · intro e
      change 0 < x i*y j/S x n at h
      rw [← e,zero_mul,zero_div] at h
      exact lt_irrefl _ h
    · intro e
      change 0 < x i*y j/S x n at h
      rw [← e,mul_zero,zero_div] at h
      exact lt_irrefl _ h
  refine ⟨fun _ _ => 0,?_,?_,?_⟩
  · intro i hi
    simp only [S,sum_const_zero]
    linarith [xp i hi,b i hi]
  · intro j hj
    rw [sum_const_zero]
    linarith [yp j hj,c j hj]
  intro i hi j hj
  exact ⟨le_rfl,fun h => (lt_irrefl _ h).elim⟩

lemma thin {y : ℕ → ℝ} {d : ℝ} (yp : ∀ i < n, 0 ≤ y i) (dp : 0 ≤ d)
    (h : d ≤ S y n) :
    ∃ x : ℕ → ℝ, S x n=d ∧ ∀ i < n, 0 ≤ x i ∧ x i ≤ y i := by
  by_cases pos : 0<S y n
  · refine ⟨fun i => d/S y n*y i,?_,?_⟩
    · change (∑ i ∈ range n, d/S y n*y i)=d
      rw [← mul_sum,show ∑ i ∈ range n, y i = S y n from rfl,div_mul_cancel₀ _ pos.ne']
    intro i hi
    have a := yp i hi
    exact ⟨by positivity, mul_le_of_le_one_left a ((div_le_one pos).mpr h)⟩
  exact ⟨fun _ => 0,by simp [S]; linarith,fun i hi => ⟨le_rfl,yp i hi⟩⟩

def A (p : ℕ → ℝ) (u : ℝ) (i : ℕ) := max 0 (3/5*p i-u)
def upper (w : ℕ → ℝ) (u : ℝ) (k i : ℕ) := if k ≤ i then u-w i else 0
def lower (w : ℕ → ℝ) (u : ℝ) (k i : ℕ) := if i < k then u-w i else 0

lemma room (h : Plan n k p u w) (hp : ∀ i < n, 0 ≤ p i) (hu : 0<u)
    (tot : n*u=1) (sum : S p n=1) (kn : k ≤ n)
    (thick : 1-k*u ≤ 3/5*(1-S p k)) :
    S (upper w u k) n ≤ S (A p u) n := by
  have e : S (upper w u k) k=0 :=
    sum_eq_zero fun i hi => if_neg (not_le.mpr (mem_range.mp hi))
  have l : 0 ≤ S (A p u) k := sum_nonneg fun _ _ => le_max_left ..
  have j : (∑ i ∈ Ico k n, upper w u k i) ≤
      ∑ i ∈ Ico k n, (A p u i + u - 3/5*p i) := by
    apply sum_le_sum
    intro i hi
    have r := (bounds h hp hu (mem_Ico.mp hi).2).2.2.2
    unfold upper A
    rw [if_pos (mem_Ico.mp hi).1]
    rcases le_total (3/5*p i) u with o|o
    · rw [min_eq_left o] at r
      linarith [le_max_left (0:ℝ) (3/5*p i-u)]
    rw [min_eq_right o] at r
    linarith [le_max_right (0:ℝ) (3/5*p i-u)]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,csum _ kn] at j
  rw [splitAt _ kn] at sum
  rw [splitAt _ kn,splitAt (A p u) kn]
  linarith

lemma res_split (h : Plan n k p u w) (hp : ∀ i < n, 0 ≤ p i) (hu : 0<u)
    (tot : n*u=1) (sum : S p n=1) (kn : k ≤ n)
    (thick : 1-k*u ≤ 3/5*(1-S p k)) :
    ∃ v z : ℕ → ℝ, S v n = S (upper w u k) n ∧ S z n = S (lower w u k) n ∧
    ∀ i < n, 0 ≤ v i ∧ v i ≤ A p u i ∧ 0 ≤ z i ∧ w i+v i+z i=p i := by
  have up : 0 ≤ S (upper w u k) n := by
    apply sum_nonneg
    intro i hi
    have a := (bounds h hp hu (mem_range.mp hi)).2.2.1
    unfold upper
    split <;> linarith
  obtain ⟨v,hv,hv'⟩ := thin (fun i _ => le_max_left 0 (3/5*p i-u)) up (room h hp hu tot sum kn thick)
  refine ⟨v,fun i => p i-w i-v i,hv,?_,?_⟩
  · have eq : S (upper w u k) n + S (lower w u k) n = n*u-S w n := by
      unfold S
      rw [← sum_add_distrib,← show (∑ _i ∈ range n, u)=n*u by simp,← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      unfold upper lower
      by_cases q : k ≤ i
      · simp [q,not_lt.mpr q]
      simp [q,lt_of_not_ge q]
    change (∑ i ∈ range n, (p i-w i-v i))=_
    rw [sum_sub_distrib,sum_sub_distrib]
    unfold S at *
    linarith
  intro i hi
  have a := bounds h hp hu hi
  have b := hv' i hi
  refine ⟨b.1,b.2,?_,by ring⟩
  have e : v i ≤ max 0 (3/5*p i-u) := b.2
  rcases le_max_iff.mp e with c|c <;> linarith [hp i hi,a.2.1,a.2.2.1]
end
end RankReserve
open Finset
namespace RankReserve
noncomputable section
set_option maxHeartbeats 1500000
variable {n a k : ℕ} {p w : ℕ → ℝ} {u : ℝ}

def Joint (n : ℕ) (p : ℕ → ℝ) (u : ℝ) (J : ℕ → ℕ → ℝ) :=
  (∀ i < n, ∀ j < n, 0 ≤ J i j ∧ (i < j → J i j=0)) ∧
  (∀ i < n, S (J i) n=p i) ∧ (∀ j < n, (∑ i ∈ range n, J i j)=u) ∧
  501/1000 ≤ ∑ i ∈ range n, J i i

lemma assemble (h : Plan n k p u w) (hp : ∀ i < n, 0 ≤ p i)
    (inc : Increasing p n) (hu : 0<u)
    (tot : n*u=1) (sum : S p n=1) (kn : k ≤ n)
    (thick : 1-k*u ≤ 3/5*(1-S p k)) :
    ∃ J, Joint n p u J ∧ ∀ i < n, ∀ a, k ≤ a → a ≤ n → a ≤ i →
      2/5*p i-(w i-E p u i) ≤ S (J i) a := by
  obtain ⟨v,z,hv,hz,info⟩ := res_split h hp hu tot sum kn thick
  have up : ∀ i<n, 0 ≤ upper w u k i := by
    intro i hi
    unfold upper
    split
    · exact sub_nonneg.mpr (bounds h hp hu hi).2.2.1
    exact le_rfl
  have dn : ∀ i<n, 0 ≤ lower w u k i := by
    intro i hi
    unfold lower
    split
    · exact sub_nonneg.mpr (bounds h hp hu hi).2.2.1
    exact le_rfl
  obtain ⟨X,xr,xc,xp⟩ := flow (fun i hi => (info i hi).1) up hv
  obtain ⟨Y,yr,yc,yp⟩ := flow (fun i hi => (info i hi).2.2.1) dn hz
  let J := fun i j => (if i=j then w i else 0)+X i j+Y i j
  have pos : ∀ i<n, ∀ j<n, 0 ≤ J i j := by
    intro i hi j hj
    exact add_nonneg (add_nonneg (ite_nonneg (bounds h hp hu hi).1 le_rfl) (xp i hi j hj).1)
      (yp i hi j hj).1
  refine ⟨J,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi j hj
    refine ⟨pos i hi j hj,fun ij => ?_⟩
    have ip := inc i j ij.le hj
    have b := (info i hi).2.1
    have e := (info i hi).2.2.2
    have f := (info i hi).1
    have g := bounds h hp hu hj
    have xx : X i j=0 := by
      by_contra l
      obtain ⟨r,t⟩ := (xp i hi j hj).2 ((xp i hi j hj).1.lt_of_ne (Ne.symm l))
      unfold A at b
      unfold upper at t
      split at t
      · rcases le_max_iff.mp b with c|c
        · linarith
        have d : min (3/5*p j) u ≤ w j := g.2.2.2
        rcases min_le_iff.mp d with d|d <;> linarith
      exact lt_irrefl _ t
    have yy : Y i j=0 := by
      by_contra l
      obtain ⟨r,t⟩ := (yp i hi j hj).2 ((yp i hi j hj).1.lt_of_ne (Ne.symm l))
      unfold lower at t
      split at t
      · rename_i jk
        have c := h.2.1 j jk
        have d := h.2.1 i (ij.trans jk)
        simp only [D,clip,one_mul] at c d
        rw [c] at t
        have q : p j < u := by
          by_contra! m
          rw [min_eq_right m] at t
          linarith
        rw [d,min_eq_left (ip.trans q.le)] at e
        linarith
      exact lt_irrefl _ t
    simp [J,ij.ne,xx,yy]
  · intro i hi
    unfold J S
    rw [sum_add_distrib,sum_add_distrib,show ∑ j ∈ range n, X i j=v i from xr i hi,
      show ∑ j ∈ range n, Y i j=z i from yr i hi]
    simpa [hi] using (show (∑ j ∈ range n, if i=j then w i else 0)+v i+z i=p i from by
      simpa [hi] using (info i hi).2.2.2)
  · intro j hj
    unfold J
    rw [sum_add_distrib,sum_add_distrib,xc j hj,yc j hj]
    by_cases e : k ≤ j
    · simp [upper,lower,hj,e,not_lt.mpr e]
    simp [upper,lower,hj,e,lt_of_not_ge e]
  · apply le_trans h.2.2.1
    apply sum_le_sum
    intro i hi
    have l := mem_range.mp hi
    simp only [J,if_true]
    linarith [(xp i l i l).1,(yp i l i l).1]
  intro i hi a ka an ai
  have yy : S (Y i) n=S (Y i) a := by
    rw [splitAt _ an]
    refine (add_eq_left.mpr ?_)
    apply sum_eq_zero
    intro j hj
    obtain ⟨aj,jn⟩ := mem_Ico.mp hj
    have c := yp i hi j jn
    by_contra q
    have r := (c.2 (c.1.lt_of_ne (Ne.symm q))).2
    simp [lower,not_lt.mpr (ka.trans aj)] at r
  have q : S (Y i) a ≤ S (J i) a := by
    apply sum_le_sum
    intro j hj
    have l := (mem_range.mp hj).trans_le an
    unfold J
    rw [if_neg (ne_of_gt ((mem_range.mp hj).trans_le ai))]
    linarith [(xp i hi j l).1]
  rw [← yy,yr i hi] at q
  have b := (info i hi).2.1
  have e := (info i hi).2.2.2
  unfold A at b
  unfold E clip
  rcases le_total (3/5*p i) u with m|m
  · rw [min_eq_left m]
    rw [max_eq_left (sub_nonpos.mpr m)] at b
    linarith
  rw [min_eq_right m]
  rw [max_eq_right (sub_nonneg.mpr m)] at b
  linarith
end
end RankReserve
open Finset
namespace RankReserve
noncomputable section
set_option maxHeartbeats 1400000
variable {n a k : ℕ} {p w : ℕ → ℝ} {u : ℝ}

def Protect (n : ℕ) (p : ℕ → ℝ) (u : ℝ) (J : ℕ → ℕ → ℝ) :=
  ∀ a ≤ n, ∀ f : ℕ → ℝ, (∀ i<n, 0 ≤ f i ∧ f i ≤ 1) →
    (a*u)^3 ≤ S (fun i => f i*p i) n →
    (a*u)^6 ≤ S (fun i => f i*p i) a →
    a*u-499/1000 ≤ S (fun i => f i*S (J i) a) n

lemma reserve (hp : ∀ i < n, 0 ≤ p i)
    (h : Plan n k p u w) (hu : 0 < u) (ku : k*u=499/1000)
    {J : ℕ → ℕ → ℝ} (joint : Joint n p u J)
    (tail : ∀ i < n, ∀ a, k ≤ a → a ≤ n → a ≤ i →
      2/5*p i-(w i-E p u i) ≤ S (J i) a) : Protect n p u J := by
  intro a an f hf fm fg
  by_cases ka : k≤a
  · have l : S (fun i => f i*S (J i) a) a=S (fun i => f i*p i) a := by
      apply sum_congr rfl
      intro i hi
      have ia := mem_range.mp hi
      have v := joint.2.1 i (ia.trans_le an)
      rw [splitAt _ an,sum_eq_zero (s:=Ico a n) (f:=J i) (fun j hj =>
        (joint.1 i (ia.trans_le an) j (mem_Ico.mp hj).2).2 (ia.trans_le (mem_Ico.mp hj).1)),add_zero] at v
      exact congrArg (fun z => f i*z) v
    have q : (∑ i ∈ Ico a n, (2/5*(f i*p i)-(w i-E p u i))) ≤
        ∑ i ∈ Ico a n, f i*S (J i) a := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ai,h_i⟩ := mem_Ico.mp hi
      have e := mul_le_mul_of_nonneg_left (tail i h_i a ka an ai) (hf i h_i).1
      have b := mul_le_of_le_one_left (sub_nonneg.mpr (h.1 i h_i).1) (hf i h_i).2
      linarith only [b,e]
    have bound := h.2.2.2 a ka an
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib] at q
    rw [splitAt _ an,splitAt (E p u) an] at bound
    unfold B at bound
    rw [splitAt _ an] at fm
    rw [splitAt _ an,l]
    linarith only [q,bound,fm,fg]
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge ka)) hu.le
  apply le_trans (b:=0) (by linarith)
  exact sum_nonneg fun i hi => mul_nonneg (hf i (mem_range.mp hi)).1
    (sum_nonneg fun j hj => (joint.1 i (mem_range.mp hi) j ((mem_range.mp hj).trans_le an)).1)
end
end RankReserve

theorem condorcet_rank_universal_shared_reply (n k : ℕ) (u : ℝ) (p : ℕ → ℝ)
    (hu : 0 < u) (tot : n*u=1) (ku : k*u=499/1000)
    (hp : ∀ i<n, 0 ≤ p i) (sum : RankReserve.S p n=1) (inc : RankReserve.Increasing p n)
    (pw : ∀ i ≤ n, (i*u)^4 ≤ RankReserve.S p i) (small : RankReserve.S p k ≤ 33/200) :
    ∃ J, RankReserve.Joint n p u J ∧ RankReserve.Protect n p u J := by
  have kn : k ≤ n := by
    by_contra! c
    have h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr c) hu
    linarith
  obtain ⟨w,h⟩ := RankReserve.plan hp inc hu tot pw kn
  obtain ⟨J,j,q⟩ := RankReserve.assemble h hp inc hu tot sum kn (by linarith)
  exact ⟨J,j,RankReserve.reserve hp h hu ku j q⟩
