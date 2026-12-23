import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationMesh

/-!
# condorcet_rank_replication_clipped

Topic: social_choice   Node: a15f7b43c4d7

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/clipped_recurrence.md.

For n=2000m with m positive and h=1/n, take any nonnegative nondecreasing real sequence A up to n ending at least at .97074. In each block of m bins assume the increment of A times the explicit block weight is at most h. The weight uses T², T²(1+T³), T²(1+40T³/27) on segments of the lower 49 percent, then reciprocal table prices, rounded down at ten decimal places. The sum of the increments of (i h)² A(i)² each clipped at h is at least .501.
-/

open Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
namespace RankCubic

def D : ℕ := 2000
def K : ℕ := 100000
def W : ℕ := 10^10
def L : ℕ := 3*D^2*W*K^3
def inverse (j : ℕ) : ℕ :=
  if j<500 then W*j^2/D^2
  else if j<800 then W*j^2*(D^3+j^3)/D^5
  else if j<980 then W*j^2*(27*D^3+40*j^3)/(27*D^5)
  else W*K/RankDual.rr j
def tangent (j : ℕ) : ℕ :=
  if j<5 then 0 else if j<786 then 44614
  else if j<800 then 44614+(j-786)*4119/14
  else if j<958 then 48733
  else if j<980 then 48733+(j-958)*3847/22
  else if j<1189 then 52580
  else (97074*D-RankDual.rest RankDual.rr j)/D
def old (j : ℕ) := inverse (j-1)
def quad (j : ℕ) := 3*(2*j+1)*W*K
def cube (j : ℕ) := 2*D*(inverse j+j*(inverse j-old j))
def slope : ℕ → ℕ
  | 0 => 0
  | j+1 => slope j + 2*quad j*tangent j + 3*cube j*tangent j^2
def fee (j : ℕ) :=
  (slope (j+1)-3*D^2*K^2*inverse j)*K*W/(D*inverse j)+1
def cost : ℕ → ℕ
  | 0 => 0
  | j+1 => cost j + quad j*tangent j^2+2*cube j*tangent j^3+fee j
def valid (j : ℕ) := old j ≤ inverse j ∧
    slope (j+1)*K*W ≤ 3*D^2*K^3*inverse j*W + fee j*D*inverse j
instance validDec (j : ℕ) : Decidable (valid j) := by unfold valid; infer_instance
def check : ℕ → Bool
  | 0 => true
  | j+1 => check j && decide (valid j)
lemma allRows {n : ℕ} (hn : check n=true) {j : ℕ} (hj : j<n) : valid j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|l
    · subst j
      exact of_decide_eq_true hn.2
    exact ih hn.1 l
lemma checked : check 2000=true := by decide +kernel
lemma final : 501*L+1000*(cost 2000+2*D^2*old 2000*97074^3) ≤
    1000*slope 2000*97074 := by decide +kernel
end RankCubic

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200
namespace RankCubic
noncomputable section

def E (t b a : ℝ) := max 0 (t^2*(b^2-a^2))
def F (t b : ℝ) := b-2/3*t*b^3
def path (A : ℕ → ℝ) (h : ℝ) (i : ℕ) :=
  min h ((((i:ℝ)+1)*h)^2*A (i+1)^2-((i:ℝ)*h)^2*A i^2)

lemma deficit (t v b a z : ℝ) (ht : 0 ≤ t) (hv : t ≤ v)
    (ha : 0 ≤ a) (haz : a ≤ z) :
    E t b a + (v^2-t^2)*b^2 ≤ v^2*z^2-t^2*a^2 + E v b z := by
  have g := sub_nonneg.mpr (pow_le_pow_left₀ ht hv 2)
  unfold E
  rcases le_total 0 (b^2-a^2) with p|p
  · rw [max_eq_right (mul_nonneg (sq_nonneg _) p)]
    linarith only [le_max_right (0:ℝ) (v^2*(b^2-z^2))]
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) p)]
  linarith only [mul_nonneg g (sub_nonneg.mpr p),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haz 2) (sq_nonneg v),
    le_max_left (0:ℝ) (v^2*(b^2-z^2))]

lemma paid (t v w h x b : ℝ) (hv : 0 ≤ v) (ht : v=t+h)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (hx : 0 ≤ x) (hb : x ≤ b)
    (bound : w*(b-x) ≤ h) (eq : x=0 ∨ w*(b-x)=h) :
    w*(F v b-F t x)+(v^2-t^2)*x^2+2/3*w*h*x^3 ≤ h := by
  have b0 := hx.trans hb
  unfold F
  rcases eq with rfl|eq
  · linarith only [bound,show 0 ≤ w*v*b^3 by positivity]
  have up := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hb 2) (mul_nonneg hv hh)
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hx) (mul_nonneg hv hh)
  subst v
  linarith only [up,up',eq,congrArg (fun u => (t+h)*b^2*u) eq,congrArg (fun u => (t+h)*x^2*u) eq,
    congrArg (fun u => (t+h)*b*x*u) eq, show 0 ≤ h^2*x^2 by positivity]

lemma one (t v w h a z b : ℝ)
    (ht : 0 ≤ t) (hh : 0 < h) (hv : v=t+h) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (haz : a ≤ z) (lim : w*(z-a) ≤ h) (hb : 0 ≤ b) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ b ∧ w*(b-x) ≤ h ∧
      E t x a + (w*(F v b-F t x)+(v^2-t^2)*x^2+2/3*w*h*x^3) ≤
        min h (v^2*z^2-t^2*a^2)+E v b z := by
  have tv : t ≤ v := by linarith
  have v0 := ht.trans tv
  rcases le_total (v^2*z^2-t^2*a^2) h with l|l
  · refine ⟨b,hb,le_rfl,by simpa using hh.le,?_⟩
    rw [min_eq_right l]
    have d := deficit t v b a z ht tv ha haz
    unfold F
    subst v
    linarith only [d]
  rw [min_eq_left l]
  rcases le_total (w*b) h with sm|sm
  · refine ⟨0,le_rfl,hb,by simpa using sm,?_⟩
    have me := paid t v w h 0 b v0 hv hw hh.le le_rfl hb (by simpa using sm) (Or.inl rfl)
    have z0 : E t 0 a=0 := by
      unfold E
      rw [max_eq_left]
      linarith only [show 0 ≤ t^2*a^2 by positivity]
    rw [z0,zero_add]
    exact me.trans (le_add_of_nonneg_right (le_max_left _ _))
  have p : 0 < w := lt_of_le_of_ne hw (by intro r;rw [← r,zero_mul] at sm;linarith)
  let x := b-h/w
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by linarith only [sm]))
  have xb : x ≤ b := sub_le_self _ (by positivity)
  have e : w*(b-x) = h := by unfold x;field_simp <;> ring
  refine ⟨x,hx,xb,e.le,?_⟩
  rw [add_comm h]
  refine add_le_add ?_ (paid t v w h x b v0 hv hw hh.le hx xb e.le (Or.inr e))
  · unfold E
    refine max_le (le_max_left _ _) ?_
    rcases le_total x a with le|le
    · have w0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
        (sub_nonpos.mpr (pow_le_pow_left₀ hx le 2))
      exact w0.trans (le_max_left _ _)
    have diff : x-a ≤ b-z := by
      apply le_of_mul_le_mul_left _ p
      linarith only [lim,e]
    have up : x^2-a^2 ≤ b^2-z^2 := by
      linarith only [mul_le_mul diff (add_le_add xb haz) (add_nonneg hx ha)
        ((sub_nonneg.mpr le).trans diff)]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (pow_le_pow_left₀ ht tv 2) up
      (sub_nonneg.mpr (pow_le_pow_left₀ ha le 2)) (sq_nonneg _)

end
end RankCubic

open Finset
set_option maxHeartbeats 2600000
namespace RankCubic
noncomputable section
def prefixCost (h : ℝ) (A : ℕ → ℝ) (i : ℕ) := ∑ r ∈ range i, path A h r
def bound (h : ℝ) (A : ℕ → ℝ) (i : ℕ) (b : ℝ) :=
  prefixCost h A i + E (i*h) b (A i)
def blockCost (t v w x b : ℝ) :=
  w*(F v b-F t x)+(v^2-t^2)*x^2+2/3*w*(v-t)*x^3

lemma chain (t v u w x z b : ℝ)
    (v0 : 0 ≤ v) (vu : v ≤ u) (w0 : 0 ≤ w) (x0 : 0 ≤ x) (xz : x ≤ z) :
    blockCost t u w x b ≤ blockCost t v w x z + blockCost v u w z b := by
  unfold blockCost
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 xz 2)
      (sub_nonneg.mpr (pow_le_pow_left₀ v0 vu 2)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 xz 3) (mul_nonneg w0 (sub_nonneg.mpr vu))]

lemma carry (h w : ℝ) (A : ℕ → ℝ) (s k : ℕ)
    (hh : 0 < h) (hw : 0 ≤ w)
    (caps : ∀ i, s ≤ i → i < s+k →
      0 ≤ A i ∧ A i ≤ A (i+1) ∧ w*(A (i+1)-A i) ≤ h)
    (b : ℝ) (b0 : 0 ≤ b) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ b ∧ w*(b-x) ≤ (k:ℝ)*h ∧
      bound h A s x + blockCost (s*h) (↑(s+k)*h) w x b ≤ bound h A (s+k) b := by
  induction k generalizing b with
  | zero =>
    refine ⟨b,b0,le_rfl,by simp,?_⟩
    simp [blockCost]
  | succ k ih =>
    obtain ⟨a,z,lim⟩ := caps (s+k) (by omega) (by omega)
    have t0 : 0 ≤ (↑(s+k):ℝ)*h := by positivity
    obtain ⟨u,u0,ub,wu,step⟩ := one (↑(s+k)*h) (((↑(s+k):ℝ)+1)*h) w h (A (s+k))
      (A (s+k+1)) b t0 hh (by ring) hw a z lim b0
    obtain ⟨x,x0,xu,wx,e⟩ := ih (fun i hi hu => caps i hi (by omega)) u u0
    refine ⟨x,x0,xu.trans ub,?_,?_⟩
    · rw [Nat.cast_succ]
      linarith only [wu,wx]
    have left := chain (s*h) (↑(s+k)*h) (((↑(s+k):ℝ)+1)*h) w x u b
      t0 (by linarith) hw x0 xu
    have last : bound h A (s+k) u+blockCost (↑(s+k)*h) (((↑(s+k):ℝ)+1)*h) w u b ≤
        bound h A (s+k+1) b := by
      unfold bound prefixCost blockCost
      rw [sum_range_succ,path,Nat.cast_succ]
      linarith only [step]
    rw [Nat.add_succ,Nat.cast_succ]
    linarith only [left,e,last]

def perf (t w g c b : ℝ) := g*b-2/3*t*w*b^3-c

lemma tangent_bound (x y a d : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (2*a*y+3*d*y^2)*x-(a*y^2+2*d*y^3) ≤ a*x^2+d*x^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ a+d*(x+2*y) by positivity)]

lemma combine (t v w u g G c C x b y fee : ℝ)
    (ht : 0 ≤ t) (tv : v=t+1/2000) (hu : 0 ≤ u) (uw : u ≤ w)
    (hx : 0 ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (pay : w*(b-x) ≤ 1/2000)
    (fe : 0 ≤ fee) (pq : G-w ≤ fee*2000*w)
    (gg : G=g+2*(v^2-t^2)*y+3*(2/3*(v*w-t*u))*y^2)
    (cc : C=c+(v^2-t^2)*y^2+2*(2/3*(v*w-t*u))*y^3+fee) :
    perf v w G C b ≤ perf t u g c x+blockCost t v w x b := by
  have vt : t ≤ v := by linarith only [tv]
  have p := tangent_bound x y (v^2-t^2) (2/3*(v*w-t*u)) hx hy
    (sub_nonneg.mpr (pow_le_pow_left₀ ht vt 2))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (mul_le_mul vt uw hu (ht.trans vt))))
  have f : (G-w)*(b-x) ≤ fee := by
    linarith only [mul_le_mul_of_nonneg_right pq (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left pay fe]
  unfold perf blockCost F
  linarith only [p,f,cc,congrArg (fun q => q*x) gg]

end
end RankCubic

open Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
namespace RankCubic
noncomputable section

def T (j : ℕ) : ℝ := (j:ℝ)/2000
def weight (j : ℕ) : ℝ := (inverse j:ℝ)/10000000000
def leftWeight (j : ℕ) : ℝ := (old j:ℝ)/10000000000
def Y (j : ℕ) : ℝ := (tangent j:ℝ)/100000
def G (j : ℕ) : ℝ := (slope j:ℝ)/(3*2000^2*10000000000*100000^2)
def C (j : ℕ) : ℝ := (cost j:ℝ)/(3*2000^2*10000000000*100000^3)
def tax (j : ℕ) : ℝ := (fee j:ℝ)/(3*2000^2*10000000000*100000^3)

lemma step (j : ℕ) (hj : j < 2000) :
    leftWeight j ≤ weight j ∧
    G (j+1)-weight j ≤ tax j*2000*weight j ∧
    G (j+1)=G j+2*(T (j+1)^2-T j^2)*Y j+
      3*(2/3*(T (j+1)*weight j-T j*leftWeight j))*Y j^2 ∧
    C (j+1)=C j+(T (j+1)^2-T j^2)*Y j^2+
      2*(2/3*(T (j+1)*weight j-T j*leftWeight j))*Y j^3+tax j := by
  obtain ⟨p,q⟩ := allRows checked hj
  have pn := (Nat.cast_le (α:=ℝ)).mpr p
  have qn := (Nat.cast_le (α:=ℝ)).mpr q
  unfold D W K at qn
  push_cast at qn
  unfold leftWeight weight T G C tax Y
  refine ⟨by linarith only [pn],by linarith only [qn],?_,?_⟩
  · rw [slope]
    unfold quad cube W K D
    rw [Nat.cast_add,Nat.cast_add]
    push_cast [Nat.cast_sub p]
    ring
  rw [cost]
  unfold quad cube W K D
  push_cast [Nat.cast_sub p]
  ring

lemma close :
    501/1000 ≤ perf (T 2000) (leftWeight 2000) (G 2000) (C 2000) (97074/100000) := by
  have q := (Nat.cast_le (α:=ℝ)).mpr final
  unfold L D W K at q
  push_cast at q
  unfold perf T leftWeight G C
  push_cast
  linarith only [q]

lemma blocks (m j : ℕ) (h : ℝ) (A : ℕ → ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000)
    (cap : ∀ i < 2000*m,
      0 ≤ A i ∧ A i ≤ A (i+1) ∧ weight (i/m)*(A (i+1)-A i) ≤ h)
    (hj : j ≤ 2000) (b : ℝ) (hb : 0 ≤ b) :
    perf (T j) (leftWeight j) (G j) (C j) b ≤ bound h A (j*m) b := by
  induction j generalizing b with
  | zero =>
    have z : old 0=0 := by decide +kernel
    simp [perf,T,leftWeight,G,C,slope,cost,z,bound,E,prefixCost]
  | succ j ih =>
    have w0 : 0 ≤ weight j := by unfold weight; positivity
    have row (i : ℕ) (hi : j*m ≤ i) (hi' : i < j*m+m) :
        0 ≤ A i ∧ A i ≤ A (i+1) ∧ weight j * (A (i+1)-A i) ≤ h := by
      rw [← Nat.succ_mul] at hi'
      have di : i/m=j := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hi'))
        ((Nat.le_div_iff_mul_le hm).mpr hi)
      simpa only [di] using cap i (hi'.trans_le (Nat.mul_le_mul_right m hj))
    obtain ⟨x,hx,xb,pay,eq⟩ := carry h (weight j) A (j*m) m hh w0 row b hb
    rw [mh] at pay
    have id (r : ℕ) : (↑(r*m):ℝ)*h=T r := by
      unfold T
      rw [Nat.cast_mul,mul_assoc,mh]
      ring
    rw [← Nat.succ_mul,id,id] at eq
    obtain ⟨uw,pq,gg,cc⟩ := step j hj
    have up : T (j+1)=T j+1/2000 := by unfold T;push_cast;ring
    have le := combine (T j) (T (j+1)) (weight j) (leftWeight j) (G j) (G (j+1))
      (C j) (C (j+1)) x b (Y j) (tax j) (by unfold T; positivity) up
      (by unfold leftWeight; positivity) uw hx xb (by unfold Y;positivity) pay
      (by unfold tax;positivity) pq gg cc
    exact le.trans ((add_le_add_left (ih (by omega) x hx) _).trans eq)

end
end RankCubic

open RankCubic

theorem condorcet_rank_replication_clipped (m : ℕ) (h : ℝ) (A : ℕ → ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000)
    (cap : ∀ i < 2000*m,
      0 ≤ A i ∧ A i ≤ A (i+1) ∧ RankCubic.weight (i/m)*(A (i+1)-A i) ≤ h)
    (last : 97074/100000 ≤ A (2000*m)) :
    501/1000 ≤ ∑ i ∈ Finset.range (2000*m),
      min h ((((i:ℝ)+1)*h)^2*A (i+1)^2-((i:ℝ)*h)^2*A i^2) := by
  have q := close.trans (blocks m 2000 h A hm hh mh cap le_rfl _ (by norm_num))
  unfold bound E at q
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (pow_le_pow_left₀ (by norm_num) last 2))),add_zero] at q
  exact q
