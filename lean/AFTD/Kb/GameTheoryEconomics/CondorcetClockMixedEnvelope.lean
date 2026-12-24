import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_mixed_envelope

Topic: social_choice   Node: eb5c959846ee

Provenance: helper lemma. OP-4157, IN-2704. Independent time comparison for the competing-clock construction. See state/campaigns/condorcet_four_tools/clock_band.md. Experiments 77049, 77051, 77052, 77054, 77060 and 77062. The independent release case of a local clock construction. This does not assume that actual shared inputs are independent.

Take four arbitrary histories of masses x and inactive parts z at ticks 0 through n, with 0<h≤10^(-12). Let x start at one and remain in [.58,1], and let z be nonnegative, nondecreasing and at most x. Each next x equals (1−h)x+h z. Suppose each x−z is at most U(1−x) with U(w)=(1−w/.42)(.999−.461w/.42). Write Z(k) for the sum over j<k of h times the product of the four x masses minus h times the product of the four z masses. With W=Z(n) plus the product of the final x masses and p=.50015/W, one has W≥.501, pZ(n)≤.42, and for every k through n the product difference at k times p is at most U(pZ(k)).
-/

noncomputable section
namespace ClockReserve
def cap : ℝ := 21/50
def target : ℝ := 10003/20000
def allowed (w : ℝ) : ℝ := (1-w/cap)*(999/1000 - (461/1000)*(w/cap))
def fast (h : ℝ) (x z : ℕ → Fin 4 → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, h*((∏ i, x j i) - ∏ i, z j i)
end ClockReserve
open Finset ClockQuad ClockRace ClockMean ClockBand ClockReserve
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

open Finset ClockQuad ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

lemma signs {r : ℝ} (rp : 0 < r) (ru : r ≤ 1) :
    0 ≤ I r ∧ I r ≤ 1 ∧ -2 ≤ I r + β*J r ∧ I r+β*J r ≤ 0 := by
  have u : 0 ≤ τ r ∧ τ r ≤ 21/50 := by
    unfold τ H
    constructor <;> nlinarith [mul_nonneg rp.le (sub_nonneg.mpr ru),sq_nonneg (1-r)]
  obtain ⟨t,v⟩ := u
  unfold I J β
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (21/50-τ r)]

def marked (z c : ℝ) := base z c / sc c
def lost (z c k : ℝ) := sc c * R ((marked z c+k)/4) 1
def safe (z c k : ℝ) := L ≤ (marked z c+k)/4 ∧ (marked z c+k)/4 ≤ 1
lemma lost_le {z c k y : ℝ} (sy : L ≤ y) (uy : y ≤ 1) (sc0 : safe z c k) :
    sc c * R y 1 + ((base z c + k*sc c)/4-sc c*y)*Q y 1 ≤ lost z c k := by
  have t := mul_le_mul_of_nonneg_left (slope sy uy sc0.1 sc0.2) (scale_pos c).le
  have h : sc c * marked z c = base z c := mul_div_cancel₀ _ (scale_pos c).ne'
  unfold lost
  linear_combination t - Q y 1 / 4 * h

lemma lost_convex {z c a b k t : ℝ} (sa : safe z a k) (sb : safe z b k) (s0 : safe z c k)
    (tp : 0 ≤ t) (tu : t ≤ 1) (e : c = (1-t)*a+t*b) (f : sc c = (1-t)*sc a+t*sc b) :
    lost z c k ≤ (1-t)*lost z a k+t*lost z b k := by
  let y := (marked z c+k)/4
  have u := mul_le_mul_of_nonneg_left (lost_le s0.1 s0.2 sa) (sub_nonneg.mpr tu)
  have v := mul_le_mul_of_nonneg_left (lost_le s0.1 s0.2 sb) tp
  have h : sc c * marked z c = base z c := mul_div_cancel₀ _ (scale_pos c).ne'
  have x : (1-t)*base z a + t*base z b = base z c := by rw [e]; unfold base; ring
  have g : ((1-t)*((base z a + k*sc a)/4-sc a*y)+
      t*((base z b + k*sc b)/4-sc b*y)) = 0 := by
    linear_combination x/4 + (y-k/4)*f - h/4
  have eq : (1-t)* (sc a*R y 1)+ t*(sc b*R y 1) = lost z c k := by
    change _ = sc c * R y 1
    rw [f]; ring
  have g2 := congrArg (fun w => w*Q y 1) g
  dsimp only [y] at g2 eq
  linarith only [u,v,eq,g2]

lemma lin {a b c : ℝ} (ac : a ≤ c) (cb : c ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ c = (1-t)*a+t*b := by
  rcases (ac.trans cb).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  refine ⟨(c-a)/(b-a),div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith),?_⟩
  linarith only [div_mul_cancel₀ (c-a) (sub_ne_zero.mpr e.ne')]

lemma shape_le {z a b c t : ℝ} (ac : a ≤ c) (cb : c ≤ b) (e : c = (1-t)*a+t*b) :
    (1-t)*C (base z a) 1+t*C (base z b) 1 ≤ C (base z c) 1 := by
  have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr ac) (sub_nonneg.mpr cb)) (sq_nonneg z)
  rw [e] at g ⊢
  unfold C base ClockMean.V shape H
  linarith only [g]
end
end ClockMean

open Finset ClockQuad ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

variable {z r : ℝ} {b : Bool} (p : Param z r b)
include p
lemma bound_mark {c : ℝ} (h : startAt z b ≤ c ∧ c ≤ 1) :
    L ≤ marked z c ∧ marked z c ≤ 1 := by
  have a := in_bounds p h.1 h.2
  exact ⟨scale_lo a.1 a.2.2,scale_hi a.2.1⟩

lemma affine {c : ℝ} (h : startAt z b ≤ c ∧ c ≤ 1) :
    ∃ i j : Fin 4, ∃ t : ℝ,
      let a := endpt z r b i
      let d := endpt z r b j
      0 ≤ t ∧ t ≤ 1 ∧ c = (1-t)*a+t*d ∧ sc c = (1-t)*sc a+t*sc d ∧
      (1-t)*off z a+t*off z d ≤ off z c := by
  obtain ⟨_,e,f,g⟩ := ends p
  rcases le_total c (1-den r) with l|l
  · obtain ⟨t,u,v,w⟩ := lin h.1 l
    refine ⟨0,1,t,?_⟩
    change 0 ≤ t ∧ t ≤ 1 ∧ c = (1-t)*startAt z b + t*(1-den r) ∧ _
    refine ⟨u,v,w,?_,?_⟩
    · change sc c = (1-t)*sc (startAt z b) + t*sc (1-den r)
      rw [ClockCert.sc_lo (l.trans f),ClockCert.sc_lo (e.trans f),ClockCert.sc_lo f]
      ring
    · change (1-t)*off z (startAt z b)+t*off z (1-den r) ≤ off z c
      rw [active p le_rfl e,active p e le_rfl,active p h.1 l]
      exact shape_le h.1 l w
  rcases le_total c L with a|a
  · obtain ⟨t,u,v,w⟩ := lin l a
    refine ⟨1,2,t,u,v,w,?_,?_⟩
    · change sc c = (1-t)*sc (1-den r)+t*sc L
      rw [ClockCert.sc_lo a,ClockCert.sc_lo f,ClockCert.sc_lo le_rfl]
      ring
    · change (1-t)*off z (1-den r)+t*off z L ≤ off z c
      rw [dormant p le_rfl (f.trans g),dormant p f g,dormant p l h.2]
      exact w.symm.le
  · obtain ⟨t,u,v,w⟩ := lin a h.2
    refine ⟨2,3,t,u,v,w,?_,?_⟩
    · change sc c = (1-t)*sc L+t*sc 1
      rw [ClockCert.sc_hi a,ClockCert.sc_hi le_rfl,ClockCert.sc_hi g,w]
      ring
    · change (1-t)*off z L+t*off z 1 ≤ off z c
      rw [dormant p f g,dormant p (f.trans g) le_rfl,dormant p l h.2]
      exact w.symm.le

omit p
def simple (z r c u v w : ℝ) :=
  let x := ![base z c,base z u,base z v,base z w]
  (I r - β)*(base z c*base z u*base z v*base z w) +
    (I r+β*J r)*price x ![c,u,v,w]

lemma simple_affine (z r a d t u v w : ℝ) :
    simple z r ((1-t)*a+t*d) u v w =
      (1-t)*simple z r a u v w + t*simple z r d u v w := by
  simp [simple,price,ClockPrefix.value,base]
  ring

lemma split_score (z r c u v w : ℝ) :
    score z r ![c,u,v,w] =
      simple z r c u v w -
      (I r*sc u*sc v*sc w)*lost z c (marked z u+marked z v+marked z w) +
      (β*off z u*off z v*off z w)*off z c := by
  have a : base z ∘ ![c,u,v,w] = ![base z c,base z u,base z v,base z w] := by
    ext i; fin_cases i <;> rfl
  simp only [score,a,fee,four,av,res,lost,simple,marked]
  simp
  rw [show base z c / sc c + (base z u / sc u + base z v / sc v + base z w / sc w) =
        base z c / sc c + base z u / sc u + base z v / sc v + base z w / sc w by ring]
  ring

include p
lemma head {c u v w : ℝ} (hc : startAt z b ≤ c ∧ c ≤ 1)
    (hu : startAt z b ≤ u ∧ u ≤ 1) (hv : startAt z b ≤ v ∧ v ≤ 1)
    (hw : startAt z b ≤ w ∧ w ≤ 1) :
    ∃ j, score z r ![endpt z r b j,u,v,w] ≤ score z r ![c,u,v,w] := by
  obtain ⟨i,j,t,tp,tu,e,f,g⟩ := affine p hc
  let a := endpt z r b i
  let d := endpt z r b j
  let k := marked z u+marked z v+marked z w
  have h {y} (hy : startAt z b ≤ y ∧ y ≤ 1) : safe z y k := by
    unfold safe k
    constructor <;> linarith only [bound_mark p hy,bound_mark p hu,bound_mark p hv,bound_mark p hw]
  have sh := lost_convex (h (valid p i)) (h (valid p j)) (h hc) tp tu e f
  have hp : 0 ≤ I r*sc u*sc v*sc w := by
    have := (signs p.rp p.ru).1
    have := scale_pos u
    have := scale_pos v
    have := scale_pos w
    positivity
  have offp {y} (hy : startAt z b ≤ y ∧ y ≤ 1) : 0 ≤ off z y :=
    ((ends p).1.trans hy.1).trans (le_max_left _ _)
  have gp : 0 ≤ β*off z u*off z v*off z w := by
    have := offp hu
    have := offp hv
    have := offp hw
    unfold β
    positivity
  have sa : simple z r c u v w = (1-t)*simple z r a u v w+t*simple z r d u v w := by
    rw [e]; exact simple_affine _ _ _ _ _ _ _ _
  have cmp : (1-t)*score z r ![a,u,v,w]+t*score z r ![d,u,v,w] ≤ score z r ![c,u,v,w] := by
    rw [split_score,split_score,split_score,sa]
    unfold a d k at *
    linarith only [mul_le_mul_of_nonneg_left sh hp,mul_le_mul_of_nonneg_left g gp]
  rcases le_total (score z r ![a,u,v,w]) (score z r ![d,u,v,w]) with l|l
  · exact ⟨i,(show score z r ![a,u,v,w] ≤ _ from by
      linarith only [mul_le_mul_of_nonneg_left l tp,cmp])⟩
  · exact ⟨j,(show score z r ![d,u,v,w] ≤ _ from by
      linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr tu),cmp])⟩
end
end ClockMean

open Finset ClockQuad ClockRace ClockBand
namespace ClockMean
noncomputable section
set_option maxHeartbeats 5000000

lemma rotate (z r c u v w : ℝ) :
    score z r ![c,u,v,w] = score z r ![u,v,w,c] := by
  simp [score,fee,price,ClockPrefix.value,four,av,res]
  rw [show base z u / sc u + base z v / sc v + base z w / sc w + base z c / sc c =
        base z c / sc c + base z u / sc u + base z v / sc v + base z w / sc w by ring]
  ring

lemma score_le {z r : ℝ} {b : Bool} (p : Param z r b)
    (c : Profile) (hc : ∀ i, startAt z b ≤ c i ∧ c i ≤ 1) :
    1/10000 ≤ score z r c := by
  obtain ⟨i,hi⟩ := head p (hc 0) (hc 1) (hc 2) (hc 3)
  obtain ⟨j,hj⟩ := head p (hc 1) (hc 2) (hc 3) (valid p i)
  obtain ⟨k,hk⟩ := head p (hc 2) (hc 3) (valid p i) (valid p j)
  obtain ⟨l,hl⟩ := head p (hc 3) (valid p i) (valid p j) (valid p k)
  rw [rotate] at hi hj hk hl
  have e : ![c 0,c 1,c 2,c 3] = c := by ext x; fin_cases x <;> rfl
  rw [e] at hi
  refine le_trans ?_ (hl.trans (hk.trans (hj.trans hi)))
  have f : endpt z r b ∘ ![i,j,k,l] = ![endpt z r b i,endpt z r b j,endpt z r b k,endpt z r b l] := by
    ext x; fin_cases x <;> rfl
  rw [← f]
  exact condorcet_clock_endpoint_prices p _

lemma compressed {h Z : ℝ} (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (x c : Profile) (xu : x ≤ 1) (cp : ∀ i, 0 ≤ c i) (cx : c ≤ x)
    (est : 12*(1-h)^3*Z ≤ ClockPrefix.value 1 c - ClockPrefix.value x c) :
    Z ≤ price x c + 1/100000 := by
  have ua (i) : c i ≤ 1 := (cx i).trans (xu i)
  have h0 (i) := (cp i).trans (cx i)
  have pos : 0 ≤ ClockPrefix.value x c := by
    have := cp 0
    have := cp 1
    have := cp 2
    have := cp 3
    have := h0 0
    have := h0 1
    have := h0 2
    have := h0 3
    unfold ClockPrefix.value
    positivity
  have neg : ClockPrefix.value 1 c ≤ ClockPrefix.value 1 1 := by
    have := cp 0
    have := cp 1
    have := cp 2
    have := cp 3
    simp only [ClockPrefix.value, Pi.one_apply]
    gcongr <;> apply ua
  rw [show ClockPrefix.value 1 1 = 26 by norm_num [ClockPrefix.value]] at neg
  have a : 1-3*h ≤ (1-h)^3 := by nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 3-h by linarith)]
  have b : Z ≤ 3 := by
    by_contra! f
    linarith only [est,neg,pos,hs,a,mul_le_mul_of_nonneg_left f.le
      (show 0 ≤ (1-h)^3 by linarith)]
  unfold price
  have e := mul_le_mul_of_nonneg_left b (show 0 ≤ 1-(1-h)^3 by
    exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
  linarith only [e,est,a,hs]

lemma pay {z r : ℝ} {b : Bool} (p : Param z r b) (x c m : Profile)
    (ex : ∀ i, x i = base z (c i)) (xl : low ≤ x) (xu : x ≤ 1)
    (cp : ∀ i, 0 ≤ c i) (cx : c ≤ m) (mx : m ≤ x) (fm : floor x ≤ m)
    (Z W : ℝ) (past : Z ≤ price x c + 1/100000) (future : fee x c ≤ W-Z+1/100000) :
    β*((∏ i, x i) - ∏ i, m i) ≤ I r*W + J r*(β*Z) := by
  have hc (i) : startAt z b ≤ c i ∧ c i ≤ 1 := by
    refine ⟨?_,(cx i).trans ((mx i).trans (xu i))⟩
    unfold startAt
    split
    · have a : L ≤ x i := xl i
      rw [ex,base] at a
      unfold L at a
      rw [sub_le_comm, le_div_iff₀ p.zp]
      unfold H
      linarith only [a]
    · exact cp i
  have eq : base z ∘ c = x := (funext ex).symm
  have h := score_le p c hc
  unfold score at h
  dsimp only at h
  rw [eq] at h
  have dm : (∏ i, off z (c i)) ≤ ∏ i, m i := by
    refine prod_le_prod (fun i _ => (cp i).trans (le_max_left _ _))
      (fun i _ => max_le (cx i) ?_)
    rw [← ex]
    have e : C (x i) 1 = floor x i := by unfold floor inactive C ClockMean.V; rw [fact,mul_one]; rfl
    rw [e]; exact fm i
  have a := signs p.rp p.ru
  linarith only [h,mul_le_mul_of_nonneg_left future a.1,
    mul_le_mul_of_nonpos_left past a.2.2.2,a.2.2.1,a.2.1,
    mul_le_mul_of_nonneg_left dm (by norm_num [β] : 0 ≤ β)]
end
end ClockMean

theorem condorcet_clock_mixed_envelope
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n : ℕ)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let p := ClockReserve.target / W
    501/1000 ≤ W ∧ p * ClockReserve.fast h x z n ≤ ClockReserve.cap ∧
      ∀ k ≤ n, p * ((∏ i, x k i) - ∏ i, z k i) ≤
        ClockReserve.allowed (p * ClockReserve.fast h x z k) := by
  intro W p
  have l (j) (hj : j ≤ n) (i) : 58/100 ≤ x j i := by
    have t := (bounds j hj i).1
    unfold cap at t; linarith only [t]
  have m (j) (hj : j ≤ n) (i) : x j i-z j i ≤ shape ((1-x j i)/H) 1 := by
    have t := (bounds j hj i).2.2.2.2
    unfold allowed cap at t
    unfold shape H
    linarith only [t]
  have g (j) (hj : j ≤ n) : floor (x j) ≤ z j := by
    intro i
    unfold floor ClockRace.inactive
    rw [fact]
    unfold ClockRace.norm
    linarith only [m j hj i]
  have minw : 501/1000 ≤ W := by
    apply le_trans _ (condorcet_clock_minimum_credit h pos (by linarith) n x z start
      (fun j hj i => ⟨l j hj i,(bounds j hj i).2.1,(bounds j hj i).2.2.1,
        (bounds j hj i).2.2.2.1,m j hj i⟩) nextTick)
    norm_num
  have wp : 0 < W := by linarith
  have prefixBound (k) (hk : k ≤ n) := condorcet_clock_prefix_prices h pos (by linarith) k x z start
    (fun j hj i => ⟨(bounds j (hj.trans hk) i).2.2.1,(bounds j (hj.trans hk) i).2.2.2.1,
      (bounds j (hj.trans hk) i).2.1⟩) (fun j hj => inactive j (hj.trans_le hk))
      (fun j hj => nextTick j (hj.trans_le hk))
  refine ⟨minw,le_trans ((prefixBound n le_rfl).2 (l n le_rfl)) (by norm_num [cap]),?_⟩
  intro k hk
  rcases Nat.eq_zero_or_pos k with e|kp
  · subst k
    have z0 : 0 ≤ ∏ i, z 0 i := prod_nonneg fun i _ => (bounds 0 hk i).2.2.1
    rw [show fast h x z 0 = 0 by simp [fast],mul_zero,show allowed 0 = 999/1000 by norm_num [allowed,cap]]
    have x0 : (∏ i, x 0 i) = 1 := by simp [start]
    rw [x0]
    unfold p target
    rw [div_mul_eq_mul_div,div_le_iff₀ wp]
    linarith
  let d := 1-(1-h)^k
  have hp : 0 ≤ 1-h := by linarith
  have dp : 0 < d := sub_pos.mpr (pow_lt_one₀ hp (by linarith) kp.ne')
  have du : d ≤ 1 := sub_le_self _ (pow_nonneg hp k)
  obtain ⟨r,b,par⟩ := param dp du
  obtain ⟨c,hc,he⟩ := (prefixBound k hk).1
  have ce (i) : x k i = base d (c i) := by rw [(hc i).2.2]; unfold ClockPrefix.line base d; ring
  have cm : c ≤ z k := fun i => (hc i).2.1
  have mx : z k ≤ x k := fun i => (bounds k hk i).2.2.2.1
  have pre : fast h x z k ≤ price (x k) c+1/100000 :=
    compressed pos small (x k) c (fun i => (bounds k hk i).2.1)
      (fun i => (hc i).1) (cm.trans mx) (he c le_rfl)
  have cm' (j) (hj : j ≤ n-k) : c ≤ z (k+j) := by
    induction j with
    | zero => exact cm
    | succ j ih => exact (ih (by omega)).trans (fun i => inactive (k+j) (by omega) i)
  have post := condorcet_clock_scaled_suffix h pos small (n-k)
    (fun j => x (k+j)) (fun j => z (k+j)) c
    (fun j hj i => ⟨l _ (by omega) i,(bounds _ (by omega) i).2.1,
      (bounds _ (by omega) i).2.2.1,(bounds _ (by omega) i).2.2.2.1,
      g _ (by omega) i,cm' j hj i⟩)
    (fun j hj i => nextTick (k+j) (by omega) i)
  have eq : stream h (fun j => x (k+j)) (fun j => z (k+j)) (n-k) = W - fast h x z k := by
    have a := sum_range_add (fun j => h*((∏ i, x j i) - ∏ i, z j i)) k (n-k)
    rw [Nat.add_sub_of_le hk] at a
    unfold W fast stream
    dsimp only
    rw [Nat.add_sub_of_le hk,a]
    ring
  rw [eq] at post
  have cmp := pay par (x k) c (z k) ce (l k hk) (fun i => (bounds k hk i).2.1)
    (fun i => (hc i).1) cm mx (g k hk) (fast h x z k) W pre post
  apply le_trans (b:=I r+J r*(p*fast h x z k))
  · change β / W * _ ≤ I r+J r*(β/W*_)
    field_simp
    linarith only [cmp]
  · generalize p*fast h x z k = y
    unfold I J allowed cap
    linarith only [sq_nonneg (y-τ r)]
