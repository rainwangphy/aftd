import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit

/-!
# condorcet_clock_shared_echo_box

Topic: social_choice   Node: e7db6c940983

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77351, 77354 and 77357, state/campaigns/condorcet_four_tools/clock_echo_box.md.

At any elapsed parameter in the clock parametrization, and any fast mass through .42, the shared price with its .0001 reserve holds on the whole box of three private marks between the cubic lower endpoint and one. Both retention branches are allowed.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open ClockQuad ClockMean
namespace ClockEcho
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def edge (q : ℝ) (i : Fin 4) := 1-startProb q i
def rangeOK (q c : ℝ) := edge q 0 ≤ c ∧ c ≤ 1

lemma from_param {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f) :
    elapsed (1-r) = z ∧ 0 ≤ 1-r ∧ 1-r < 1 := by
  have l := sub_nonneg.mpr p.ru
  have h : 1-r < 1 := by linarith [p.rp]
  have po : 0 < dg (1-r) := lt_of_lt_of_le (by norm_num) (dg_bound l h.le).1
  refine ⟨(div_eq_iff po.ne').mpr ?_,l,h⟩
  have a := p.eq
  unfold ClockMean.den ClockQuad.shape ClockQuad.H at a
  unfold dg
  linarith only [a]

lemma edge0_pos {q : ℝ} (ql : 0 ≤ q) (qh : q ≤ 1) :
    0 ≤ edge q 0 := by
  have nn (a b : ℝ) (hp : 0 ≤ a) (bp : 0 ≤ b) :
      let t := a+b
      0 ≤ t^4 - (21/50*t^2+59/500*a*t+461/1000*a^2)*(t^2+a*t-999/1000*a^2) := by
    dsimp only
    ring_nf
    positivity
  have z := nn q (1-q) ql (sub_nonneg.mpr qh)
  simp only [show q+(1-q)=1 by ring] at z
  norm_num [edge,startProb,dg]
  <;> linarith only [z]

lemma widths {q : ℝ} (ql : 0 ≤ q) (qh : q ≤ 1) :
    ClockMean.L ≤ slow q ∧ slow q ≤ 1 ∧ 0 ≤ eta q ∧ eta q ≤ 1 := by
  have e := phi_range ql qh
  unfold ClockMean.L slow eta
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [e.1,e.2]

lemma first {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f) :
    ClockMean.base z (edge (1-r) 0) = slow (1-r) := by
  obtain ⟨e,l,u⟩ := from_param p
  have d : (21/50)*(1-(1-r)) = z*dg (1-r) :=
    (div_eq_iff (lt_of_lt_of_le (by norm_num) (dg_bound l u.le).1).ne').mp e
  norm_num [ClockMean.base,edge,startProb,slow,phi]
  <;> linarith only [congrArg (fun a => a*(1+(1-r)-999/1000*(1-r)^2)) d]

lemma bounds {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f) :
    ClockMean.startAt z f ≤ edge (1-r) 0 ∧ edge (1-r) 0 ≤ 1-ClockMean.den r ∧
    1-ClockMean.den r ≤ ClockMean.L ∧ ClockMean.L ≤ 1 := by
  obtain ⟨_,l,u⟩ := from_param p
  obtain ⟨_,_,e,g⟩ := ClockMean.ends p
  have t := first p
  have w := widths l u.le
  refine ⟨?_,?_,e,g⟩
  · unfold ClockMean.startAt
    split
    · have k := w.1
      unfold ClockMean.L at k
      unfold ClockMean.base at t
      unfold ClockQuad.H
      rw [sub_le_comm,le_div_iff₀ p.zp]
      linarith only [k,t]
    · exact edge0_pos l u.le
  · have lq := (dg_bound l u.le).1
    have d : dg (1-r) = ClockMean.den r := by unfold dg ClockMean.den ClockQuad.shape ClockQuad.H; ring
    have y : 0 ≤ dg (1-r) := by linarith
    rw [← d]
    have s : 0 ≤ (1-r)-999/1000*(1-r)^2 := by nlinarith
    norm_num [edge,startProb]
    <;> linarith only [mul_nonneg y s]

lemma bound_all {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f) (i : Fin 4) :
    rangeOK (1-r) (edge (1-r) i) := by
  obtain ⟨_,a,b,c⟩ := bounds p
  have e : dg (1-r) = ClockMean.den r := by unfold dg ClockMean.den ClockQuad.shape ClockQuad.H; ring
  fin_cases i
  · exact ⟨le_rfl,(a.trans b).trans c⟩
  · change edge (1-r) 0 ≤ 1-dg (1-r) ∧ 1-dg (1-r) ≤ 1
    rw [e]
    exact ⟨a,b.trans c⟩
  · have z : 1-(21/50:ℝ) = ClockMean.L := by norm_num [ClockMean.L]
    change edge (1-r) 0 ≤ 1-21/50 ∧ 1-(21/50:ℝ) ≤ 1
    rw [z]
    exact ⟨a.trans b,c⟩
  · change edge (1-r) 0 ≤ 1-0 ∧ 1-(0:ℝ) ≤ 1
    rw [sub_zero]
    exact ⟨(a.trans b).trans c, le_rfl⟩

lemma edge_two (q : ℝ) : edge q 2 = ClockMean.L := by
  change 1-21/50 = ClockMean.L
  norm_num [ClockMean.L]
lemma edge_three (q : ℝ) : edge q 3 = 1 := by
  change (1:ℝ)-0 = 1
  ring

lemma marks {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f) (i : Fin 4) :
    let q := 1-r
    ClockMean.base z (edge q i) = active q i ∧ ClockMean.off z (edge q i) = inactive q i ∧
    ClockMean.sc (edge q i) = factor i ∧ ClockMean.marked z (edge q i) = adjusted q i := by
  dsimp only
  have e : dg (1-r) = ClockMean.den r := by unfold dg ClockMean.den ClockQuad.shape ClockQuad.H; ring
  have t : ClockMean.base z (edge (1-r) i) = active (1-r) i := by
    unfold ClockMean.base edge active
    rw [(from_param p).1]
    ring
  obtain ⟨g,a,b,c⟩ := bounds p
  refine ⟨t,?_,?_⟩
  · fin_cases i
    · change ClockMean.off z (edge (1-r) 0) = _
      rw [ClockMean.active p g a,first p]
      norm_num [inactive,ClockMean.C,ClockMean.V,ClockQuad.shape,ClockQuad.H,slow]
      <;> ring
    · have eq : edge (1-r) 1 = 1-ClockMean.den r := by
        change 1-dg (1-r) = _
        rw [e]
      change ClockMean.off z (edge (1-r) 1) = _
      rw [eq,ClockMean.dormant p le_rfl (b.trans c)]
      norm_num [inactive,startProb,e]
    · have eq : edge (1-r) 2 = ClockMean.L := edge_two _
      change ClockMean.off z (edge (1-r) 2) = _
      rw [eq,ClockMean.dormant p b c]
      exact (edge_two _).symm
    · have eq : edge (1-r) 3 = 1 := edge_three _
      change ClockMean.off z (edge (1-r) 3) = _
      rw [eq,ClockMean.dormant p (b.trans c) le_rfl]
      exact (edge_three _).symm
  · by_cases h : i=3
    · subst i
      have eq : edge (1-r) 3 = 1 := edge_three _
      rw [eq]
      norm_num [factor,adjusted,ClockMean.marked,ClockMean.base,ClockCert.sc_hi c,ClockMean.L]
      <;> ring
    · have d : edge (1-r) i ≤ ClockMean.L := by
        fin_cases i
        · exact a.trans b
        · change 1-dg (1-r) ≤ _
          rw [e]
          exact b
        · exact (edge_two _).le
        · exact (h rfl).elim
      simp only [ClockMean.marked,t,ClockCert.sc_lo d,factor,adjusted,if_neg h,div_one,and_self]

end
end ClockEcho

open ClockQuad ClockMean
namespace ClockEcho
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

lemma gains (w : ℝ) (wl : 0 ≤ w) (wh : w ≤ ClockQuad.H) :
    0 ≤ J w ∧ transfer w ≤ K w ∧ 0 ≤ K w*cap w+J w*w := by
  have h (s t : ℝ) (sp : 0 ≤ s) (tp : 0 ≤ t) :
      let m := s+t
      let a := (m-ClockQuad.H*s)*m
      let b := a - t*(999/1000*m-461/1000*s)
      0 ≤ 4*(a^2+a*b+b^2)-56/25*m^4 ∧
      (4/5*m+13/10*ClockQuad.H*s)*m^3 ≤ a^2+2*a*b+3*b^2 := by
    dsimp only [ClockQuad.H]
    constructor
    · ring_nf
      positivity
    · apply sub_nonneg.mp
      ring_nf
      positivity
  have s : 0 ≤ w/ClockQuad.H := by unfold ClockQuad.H; positivity
  have t : 0 ≤ 1-w/ClockQuad.H := by unfold ClockQuad.H at *; linarith
  have a := h (w/ClockQuad.H) (1-w/ClockQuad.H) s t
  simp only [show w/ClockQuad.H+(1-w/ClockQuad.H)=1 by ring] at a
  have j : 0 ≤ J w := by
    unfold J cap ClockQuad.H
    unfold ClockQuad.H at a
    dsimp only
    linarith only [a.1]
  have k : transfer w ≤ K w := by
    unfold transfer K cap ClockQuad.H
    unfold ClockQuad.H at a
    dsimp only
    linarith only [a.2]
  have cp : 0 ≤ cap w := mul_nonneg t (by unfold ClockQuad.H at *; linarith only [wh])
  have tr : 0 ≤ transfer w := by unfold transfer; positivity
  exact ⟨j,k,add_nonneg (mul_nonneg (tr.trans k) cp) (mul_nonneg j wl)⟩

lemma budget (b : Bool) {w : ℝ} (wh : w ≤ ClockQuad.H) : 0 < β-cut b-w := by
  unfold ClockQuad.H at wh
  cases b <;> norm_num [cut,room,β] <;> linarith

def single (q w : ℝ) (b : Bool) (y z u v i j l : ℝ)
    (x d a loss : ℝ) : ℝ :=
  bill b w ⟨1-eta q, eta q*(slow q*x*y*z-l*loss-1/100000), eta q,
    x*y*z-d*u*v,d*u*v,past (elapsed q) a i j,joint x y z d u v,1⟩

lemma single_aff (q w : ℝ) (b : Bool) (y z u v i j l : ℝ)
    (x d a k x' d' a' k' t : ℝ) :
    single q w b y z u v i j l ((1-t)*x+t*x') ((1-t)*d+t*d') ((1-t)*a+t*a')
      ((1-t)*k+t*k') =
    (1-t)*single q w b y z u v i j l x d a k + t*single q w b y z u v i j l x' d' a' k' := by
  unfold single bill past pairSum joint cross
  dsimp only
  ring

lemma better (q w : ℝ) (b : Bool) (y z u v i j l : ℝ) (x d a k d' k' : ℝ)
    (wl : 0 ≤ w) (wh : w ≤ ClockQuad.H) (en : 0 ≤ eta q) (ln : 0 ≤ l)
    (up : 0 ≤ u) (vp : 0 ≤ v) (uy : u ≤ y) (vz : v ≤ z)
    (dd : d ≤ d') (kk : k' ≤ k) :
    single q w b y z u v i j l x d a k ≤ single q w b y z u v i j l x d' a k' := by
  have ok := (budget b wh).le
  obtain ⟨_,kt,vn⟩ := gains w wl wh
  have v1 := mul_nonneg (mul_nonneg vn en) (mul_nonneg ln (sub_nonneg.mpr kk))
  have v2 := mul_nonneg (mul_nonneg ok (sub_nonneg.mpr dd))
    (mul_nonneg (sub_nonneg.mpr kt) (mul_nonneg up vp))
  have yy : 0 ≤ y*z+y*v+z*u-3*u*v := by
    linarith only [mul_le_mul uy vz vp (up.trans uy),mul_le_mul_of_nonneg_right uy vp,
      mul_le_mul_of_nonneg_right vz up]
  have v3 := mul_nonneg (mul_nonneg ok (sub_nonneg.mpr dd)) yy
  unfold single bill joint cross
  dsimp only
  linarith only [v1,v2,v3]

def full (q w : ℝ) (b : Bool) (c u v : ℝ) :=
  let z := elapsed q
  let a := ClockMean.base z c
  let y := ClockMean.base z u
  let t := ClockMean.base z v
  let d := ClockMean.off z c
  let e := ClockMean.off z u
  let f := ClockMean.off z v
  let m := (slow q+ClockMean.marked z c+ClockMean.marked z u+ClockMean.marked z v)/4
  let t0 := slow q*a*y*t - ClockMean.sc c*ClockMean.sc u*ClockMean.sc v*ClockMean.R m 1 - 1/100000
  bill b w ⟨1-eta q,eta q*t0,eta q,a*y*t-d*e*f,d*e*f,
    past z (1-c) (1-u) (1-v),joint a y t d e f,1⟩

lemma split_full (q w : ℝ) (b : Bool) (c u v : ℝ) :
    let z := elapsed q
    full q w b c u v = single q w b (ClockMean.base z u) (ClockMean.base z v) (ClockMean.off z u) (ClockMean.off z v)
      (1-u) (1-v) (ClockMean.sc u*ClockMean.sc v) (ClockMean.base z c) (ClockMean.off z c) (1-c)
      (ClockMean.lost z c (slow q+ClockMean.marked z u+ClockMean.marked z v)) := by
  dsimp only [full,single,ClockMean.lost]
  rw [show ClockMean.marked (elapsed q) c + (slow q + ClockMean.marked (elapsed q) u + ClockMean.marked (elapsed q) v) =
        slow q+ClockMean.marked (elapsed q) c+ClockMean.marked (elapsed q) u+ClockMean.marked (elapsed q) v by ring]
  congr 2
  <;> ring

lemma cycle (q w : ℝ) (b : Bool) (c u v : ℝ) :
    full q w b c u v = full q w b u v c := by
  dsimp only [full,joint,cross,past,pairSum]
  rw [show slow q+ClockMean.marked (elapsed q) u+ClockMean.marked (elapsed q) v+ClockMean.marked (elapsed q) c =
        slow q+ClockMean.marked (elapsed q) c+ClockMean.marked (elapsed q) u+ClockMean.marked (elapsed q) v by ring]
  congr 2
  <;> ring

end
end ClockEcho

open ClockQuad ClockMean
namespace ClockEcho
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
variable {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f)
include p

lemma edge_mix {c : ℝ} (h : rangeOK (1-r) c) :
    ∃ i j : Fin 4, ∃ t : ℝ,
      let a := edge (1-r) i
      let d := edge (1-r) j
      0 ≤ t ∧ t ≤ 1 ∧ c = (1-t)*a+t*d ∧ ClockMean.sc c = (1-t)*ClockMean.sc a+t*ClockMean.sc d ∧
      (1-t)*ClockMean.off z a+t*ClockMean.off z d ≤ ClockMean.off z c := by
  obtain ⟨s,e,g,m⟩ := bounds p
  have q1 : edge (1-r) 1 = 1-ClockMean.den r := by
    norm_num [edge,startProb,dg,ClockMean.den,ClockQuad.shape,ClockQuad.H]
    <;> ring
  have q2 : edge (1-r) 2 = ClockMean.L := edge_two _
  have q3 : edge (1-r) 3 = 1 := edge_three _
  rcases le_total c (1-ClockMean.den r) with l|l
  · obtain ⟨t,u,v,w⟩ := ClockMean.lin h.1 l
    refine ⟨0,1,t,?_⟩
    dsimp only
    rw [q1]
    refine ⟨u,v,w,?_,?_⟩
    · rw [ClockCert.sc_lo (l.trans g),ClockCert.sc_lo (e.trans g),ClockCert.sc_lo g]
      ring
    · rw [ClockMean.active p s e,ClockMean.active p (s.trans e) le_rfl,
        ClockMean.active p (s.trans h.1) l]
      exact ClockMean.shape_le h.1 l w
  rcases le_total c ClockMean.L with a|a
  · obtain ⟨t,u,v,w⟩ := ClockMean.lin l a
    refine ⟨1,2,t,?_⟩
    dsimp only
    rw [q1,q2]
    refine ⟨u,v,w,?_,?_⟩
    · rw [ClockCert.sc_lo a,ClockCert.sc_lo g,ClockCert.sc_lo le_rfl]
      ring
    · rw [ClockMean.dormant p le_rfl (g.trans m),ClockMean.dormant p g m,ClockMean.dormant p l h.2]
      exact w.symm.le
  · obtain ⟨t,u,v,w⟩ := ClockMean.lin a h.2
    refine ⟨2,3,t,?_⟩
    dsimp only
    rw [q2,q3]
    refine ⟨u,v,w,?_,?_⟩
    · rw [ClockCert.sc_hi a,ClockCert.sc_hi le_rfl,ClockCert.sc_hi m,w]
      ring
    · rw [ClockMean.dormant p g m,ClockMean.dormant p (g.trans m) le_rfl,ClockMean.dormant p (g.trans a) h.2]
      exact w.symm.le

lemma dims {c : ℝ} (h : rangeOK (1-r) c) : 0 ≤ ClockMean.off z c ∧ ClockMean.off z c ≤ ClockMean.base z c := by
  have a := ClockMean.in_bounds p ((bounds p).1.trans h.1) h.2
  refine ⟨le_trans ((ClockMean.ends p).1.trans ((bounds p).1.trans h.1)) (le_max_left _ _),
    max_le a.2.2 ?_⟩
  have eq (y : ℝ) : ClockRace.inactive (ClockRace.norm y) = ClockMean.C y 1 := by
    unfold ClockMean.C ClockMean.V ClockRace.inactive
    rw [ClockRace.fact,mul_one]; rfl
  rw [← eq]
  exact (ClockRace.goodInput _ a.1 a.2.1).2

lemma lower_head (b : Bool) {w c u v : ℝ} (wl : 0 ≤ w) (wh : w ≤ ClockQuad.H)
    (hc : rangeOK (1-r) c) (hu : rangeOK (1-r) u) (hv : rangeOK (1-r) v) :
    ∃ i, full (1-r) w b (edge (1-r) i) u v ≤ full (1-r) w b c u v := by
  obtain ⟨i,j,t,tp,tu,e,y,g⟩ := edge_mix p hc
  let d := edge (1-r) i
  let f' := edge (1-r) j
  let k := slow (1-r)+ClockMean.marked z u+ClockMean.marked z v
  obtain ⟨hz,ql,qh⟩ := from_param p
  obtain ⟨ls,us,en,_⟩ := widths ql qh.le
  have mk {l : ℝ} (a : rangeOK (1-r) l) :=
    ClockMean.bound_mark p ⟨(bounds p).1.trans a.1,a.2⟩
  have sm {l : ℝ} (a : rangeOK (1-r) l) : ClockMean.safe z l k := by
    unfold ClockMean.safe k
    constructor <;> linarith only [mk a,mk hu,mk hv,ls,us]
  have lc := ClockMean.lost_convex (sm (bound_all p i)) (sm (bound_all p j)) (sm hc) tp tu e y
  have le : (1-t)*full (1-r) w b d u v+t*full (1-r) w b f' u v ≤
      full (1-r) w b c u v := by
    simp only [split_full,hz]
    have ma := dims p hu
    have mb := dims p hv
    have bx : ClockMean.base z c = (1-t)*ClockMean.base z d+t*ClockMean.base z f' := by
      unfold ClockMean.base d f'
      rw [e]
      ring
    have ax : 1-c = (1-t)*(1-d)+t*(1-f') := by
      unfold d f'
      linarith only [e]
    rw [← single_aff,← bx,← ax]
    exact better _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wl wh en
      (mul_nonneg (ClockMean.scale_pos u).le (ClockMean.scale_pos v).le) ma.1 mb.1 ma.2 mb.2 g lc
  rcases le_total (full (1-r) w b d u v) (full (1-r) w b f' u v) with ab|ba
  · exact ⟨i,show full (1-r) w b d u v ≤ _ by
      linarith only [le,mul_le_mul_of_nonneg_left ab tp]⟩
  · exact ⟨j,show full (1-r) w b f' u v ≤ _ by
      linarith only [le,mul_le_mul_of_nonneg_left ba (sub_nonneg.mpr tu)]⟩

lemma edge_eval (b : Bool) (w : ℝ) (i j k : Fin 4) :
    full (1-r) w b (edge (1-r) i) (edge (1-r) j) (edge (1-r) k) =
    bill b w (row (1-r) i j k) := by
  have e (l : Fin 4) : 1-edge (1-r) l = startProb (1-r) l := by unfold edge; ring
  obtain ⟨ia,ib,ic,id⟩ := marks p i
  obtain ⟨ja,jb,jc,jd⟩ := marks p j
  obtain ⟨ka,kb,kc,kd⟩ := marks p k
  dsimp only [full,row,later]
  rw [(from_param p).1,ia,ib,ic,id,ja,jb,jc,jd,ka,kb,kc,kd,e,e,e]
end
end ClockEcho

theorem condorcet_clock_shared_echo_box {z r : ℝ} {f : Bool} (p : ClockMean.Param z r f)
    (w c u v : ℝ) (b : Bool) (wl : 0 ≤ w) (wh : w ≤ 21/50)
    (hc : ClockEcho.rangeOK (1-r) c) (hu : ClockEcho.rangeOK (1-r) u)
    (hv : ClockEcho.rangeOK (1-r) v) :
    0 ≤ ClockEcho.full (1-r) w b c u v := by
  obtain ⟨i,a⟩ := ClockEcho.lower_head p b wl wh hc hu hv
  obtain ⟨j,d⟩ := ClockEcho.lower_head p b wl wh hu hv (ClockEcho.bound_all p i)
  obtain ⟨k,e⟩ := ClockEcho.lower_head p b wl wh hv (ClockEcho.bound_all p i)
    (ClockEcho.bound_all p j)
  rw [ClockEcho.cycle] at a d e
  refine le_trans ?_ (le_trans e (le_trans d a))
  rw [ClockEcho.edge_eval p]
  obtain ⟨_,l,h⟩ := ClockEcho.from_param p
  exact condorcet_clock_shared_echo_endpoints (1-r) w l h wl wh b i j k
