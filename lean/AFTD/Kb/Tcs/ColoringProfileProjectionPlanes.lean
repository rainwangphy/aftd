import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# coloring_profile_projection_planes

Topic: information   Node: 54a12075a46d

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Use tangent bounds for the projected cubic and diagonal grid tests. Check the polynomial inequalities on the resulting regions and then use the grid and the actual singleton and overlap counts to force equal first lengths and an empty triple intersection.

Take a ColoringProjection.Budget E at positive z for a finite row family F. Append rows R,S,T and denote the radius of the resulting covered graph by r. Write s,t,u for z times their respective sizes and assume 2z≤s≤t≤u<1. For all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤t assume E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). Suppose some nonnegative integer multiple j of z satisfies j+z≤s. Write x=1−s+j, y=1−t+j and w=1−u+j. Assume 1−z<y+w<1, x+yw<1−z and x+z+(y+z)(w+z)>1. Put k=z|T∩S| and l=z|T∩R|. If r<z, t−j≥4z, k≤j+z, and s=t implies l≤j+z, then s=t, t−j<1/6, 3(t−j)²<2z, t=2(j+z), k=l=j+z and the three rows have no common letter.
-/

namespace ColoringResidual
noncomputable section
open ColoringHigh ColoringTerminalPlane
variable {Y T e B z s t u E j P Q R : ℝ}

def whole (Y T e B : ℝ) : Prop :=
  ∀ P Q R : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → P+Q+R ≤ 1 →
    0 ≤ slack (Y-e) Y (1-T) B P Q R

lemma lift_plane {p q r : ℝ} (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r)
    (sm : 0 ≤ 1-p-q-r)
    (cc : 0 ≤ intercept (Y-e) Y (1-T) B p q r)
    (cp : 0 ≤ intercept (Y-e) Y (1-T) B p q r + slope (Y-e) Y (1-T) B p q r)
    (cq : 0 ≤ intercept (Y-e) Y (1-T) B p q r + slope Y (Y-e) (1-T) B q p r)
    (cr : 0 ≤ intercept (Y-e) Y (1-T) B p q r + slope (1-T) (Y-e) Y B r p q) :
    whole Y T e B := by
  intro P Q R pn' qn' rn' sm'
  exact plane pn qn rn (by linarith only [sm]) pn' qn' rn' sm' cc cp cq cr

def correct (Y T e a g : ℝ) :=
  (1-Y+e)*(1-Y)*T-g*(Y*T-e-2*(T-(Y-a)))

def exactCut (Y T e g : ℝ) :=
  (1-Y+e)*(1-Y)*T-g*(Y*T-e-(2-Y+e+Y/4)*(T-3*Y/4))

lemma whole.reduce {A : ℝ} (h : whole Y T e B) (cap : A ≤ B) :
    whole Y T e A := by
  intro P Q R pn qn rn sm
  have w := h P Q R pn qn rn sm
  unfold slack at w ⊢
  linarith only [w,mul_le_mul_of_nonneg_left cap (show 0 ≤ 3-P-Q-R by linarith only [sm])]

lemma whole.shift {s t u E j : ℝ}
    (h : whole (t-j) (1-u+j) (t-s) (E+j))
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1) :
    1-P^2-Q^2-R^2+2*P*Q*R ≤
      (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E := by
  have w := h P Q R pn qn rn sm
  unfold slack at w
  linarith only [w]

-- The supporting plane can change between endpoints. Interpolate the budget
-- and row data at a fixed (P,Q,R), keeping the nonnegative quadratic term.
lemma chord {a b c k x u v : ℝ} (ab : a < b) (ax : a ≤ x) (xb : x ≤ b)
    (kn : 0 ≤ k) (un : 0 ≤ u) (vn : 0 ≤ v)
    (id : (b-a)*c = (b-x)*u+(x-a)*v+k*(b-a)*(x-a)*(b-x)) :
    0 ≤ c := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ab)
  rw [id]
  have := sub_nonneg.mpr ax
  have hb := sub_nonneg.mpr xb
  have ha := sub_nonneg.mpr ab.le
  positivity

variable {a G L H i k : ℝ}

lemma interpolateE (lo : L ≤ e) (hi : e ≤ H)
    (l : whole Y T L (correct Y T L a G))
    (r : whole Y T H (correct Y T H a G)) :
    whole Y T e (correct Y T e a G) := by
  rcases lo.eq_or_lt with h|h
  · rwa [← h]
  intro P Q R pn qn rn sm
  apply chord (h.trans_le hi) lo hi (le_refl (0:ℝ))
    (l P Q R pn qn rn sm) (r P Q R pn qn rn sm)
  unfold slack correct
  ring

set_option maxHeartbeats 1500000 in
lemma interpolateT (yh : Y ≤ 1) (kn : 0 ≤ k)
    (lo : L ≤ T) (hi : T ≤ H)
    (l : whole Y L (i+k*L) (correct Y L (i+k*L) a G))
    (r : whole Y H (i+k*H) (correct Y H (i+k*H) a G)) :
    whole Y T (i+k*T) (correct Y T (i+k*T) a G) := by
  rcases lo.eq_or_lt with h|h
  · rwa [← h]
  intro P Q R pn qn rn sm
  have hn : 0 ≤ (3-P-Q-R)*k*(1-Y) :=
    mul_nonneg (mul_nonneg (by linarith only [sm]) kn) (sub_nonneg.mpr yh)
  apply chord (h.trans_le hi) lo hi hn
    (l P Q R pn qn rn sm) (r P Q R pn qn rn sm)
  unfold slack correct
  ring

lemma interpolateCons (lo : L ≤ T) (hi : T ≤ H)
    (l : whole Y L e (correct Y L e a G))
    (r : whole Y H e (correct Y H e a G)) :
    whole Y T e (correct Y T e a G) := by
  rcases lo.eq_or_lt with h|h
  · rwa [← h]
  intro P Q R pn qn rn sm
  apply chord (h.trans_le hi) lo hi (le_refl (0:ℝ))
    (l P Q R pn qn rn sm) (r P Q R pn qn rn sm)
  unfold slack correct
  ring

lemma interpolateExact (lo : L ≤ T) (hi : T ≤ H)
    (l : whole Y L e (exactCut Y L e G))
    (r : whole Y H e (exactCut Y H e G)) :
    whole Y T e (exactCut Y T e G) := by
  rcases lo.eq_or_lt with h|h
  · rwa [← h]
  intro P Q R pn qn rn sm
  apply chord (h.trans_le hi) lo hi (le_refl (0:ℝ))
    (l P Q R pn qn rn sm) (r P Q R pn qn rn sm)
  unfold slack exactCut
  ring

-- Independent of the choice of tangent point. The right-hand common-load
-- test gives the correction with weight z, then we can decrease the weight.
lemma out_budget (zp : 0 < z) (zu : z ≤ 1) (xs : z ≤ Y-e) (tl : Y-z ≤ T)
    (edge : 1 < 1-(Y-e)+z+(1-Y+z)*(T+z))
    (first : B ≤ (1-Y+e)*(1-Y)*T)
    (next : B+z ≤ (1-Y+e+z)*(1-Y+z)*(T+z))
    (sz : z ≤ a) (gn : 0 ≤ G) (ga : G ≤ a) :
    B ≤ correct Y T e a G := by
  let d := Y*T+Y-T-e
  have gap : d + (Y-T) ≤ 3*z := by
    dsimp [d]
    linarith only [edge,mul_nonneg (sub_nonneg.mpr zu) (show 0 ≤ T-Y+z by linarith only [tl])]
  have crit : B ≤ correct Y T e a a := by
    unfold correct
    dsimp [d] at gap
    linarith only [next,
      mul_nonneg (mul_nonneg zp.le (sub_nonneg.mpr xs)) (show 0 ≤ T-Y+z by linarith only [tl]),
      mul_nonneg (sub_nonneg.mpr sz) (show 0 ≤ 2*a+2*z-(Y*T+Y-T-e)-(Y-T)
        by linarith only [sz,gap,zp])]
  unfold correct at crit ⊢
  rcases le_total 0 (Y*T-e-2*(T-(Y-a))) with h|h
  · linarith only [crit,mul_nonneg (sub_nonneg.mpr ga) h]
  · linarith only [first,mul_nonpos_of_nonneg_of_nonpos gn h]

-- Affine endpoint in e of the form e = i*T.
lemma interpolateRatio (yh : Y ≤ 1) (kn : 0 ≤ k)
    (lo : L ≤ T) (hi : T ≤ H)
    (l : whole Y L (k*L) (correct Y L (k*L) a G))
    (r : whole Y H (k*H) (correct Y H (k*H) a G)) :
    whole Y T (k*T) (correct Y T (k*T) a G) := by
  simpa only [zero_add] using interpolateT (i := 0) (a := a) (G := G) yh kn lo hi
    (by simpa only [zero_add] using l) (by simpa only [zero_add] using r)


structure Band (z Y T e B : ℝ) : Prop where
  zp : 0 < z
  sz : z ≤ Y-e
  en : 0 ≤ e
  tu : Y+T ≤ 1
  tl : Y-z < T
  th : T < Y
  gap : 1-(Y-e)+(1-Y)*T < 1-z
  edge : 1 < 1-(Y-e)+z+(1-Y+z)*(T+z)
  first : B ≤ (1-Y+e)*(1-Y)*T
  next : B+z ≤ (1-Y+e+z)*(1-Y+z)*(T+z)

lemma band_of_tests (zp : 0 < z) (st : s ≤ t) (tu : t ≤ u)
    (test : tests z E s t u) (gj : grid z j) (sj : j+z ≤ s)
    (tl : 1-z < (1-t+j)+(1-u+j)) (th : (1-t+j)+(1-u+j) < 1)
    (gap : 1-s+j+(1-t+j)*(1-u+j) < 1-z)
    (edge : 1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z))) :
    Band z (t-j) (1-u+j) (t-s) (E+j) := by
  have js : j ≤ s := by linarith only [sj,zp]
  have gz : grid z (j+z) := gj.add ⟨1,by simp⟩
  have b := test j j gj gj le_rfl js (js.trans st) ((js.trans st).trans tu)
  have c := test _ _ gz gz le_rfl sj (sj.trans st) ((sj.trans st).trans tu)
  unfold chain at b c
  exact ⟨zp, by linarith only [sj], sub_nonneg.mpr st, by linarith only [tu],
    by linarith only [tl], by linarith only [th], by linarith only [gap],
    by linarith only [edge], by linarith only [b], by linarith only [c]⟩

lemma Band.yp (h : Band z Y T e B) : 0 < Y := by
  linarith only [h.zp,h.sz,h.en]

lemma Band.tp (h : Band z Y T e B) : 0 < T := by
  linarith only [h.tl,h.sz,h.en]

lemma Band.yh (h : Band z Y T e B) : Y ≤ 1 := by
  linarith only [h.tu,h.tp]

lemma Band.eu (h : Band z Y T e B) : e < Y*(Y-z) := by
  linarith only [h.gap,mul_nonneg (sub_nonneg.mpr h.yh) (sub_nonneg.mpr h.tl.le)]

lemma Band.budget (h : Band z Y T e B) (sz : z ≤ a)
    (gn : 0 ≤ G) (ga : G ≤ a) : B ≤ correct Y T e a G := by
  exact out_budget h.zp (by linarith only [h.yh,h.sz,h.en]) h.sz h.tl.le
    h.edge h.first h.next sz gn ga

lemma Band.budget4 (h : Band z Y T e B) (four : Y = 4*z)
    (gn : 0 ≤ G) (ga : G ≤ Y/4) : B ≤ exactCut Y T e G := by
  have c := h.next
  rw [show z = Y/4 by linarith only [four]] at c
  let f := Y*T-e-(2-Y+e+Y/4)*(T-3*Y/4)
  unfold exactCut
  rcases le_total 0 f with hf|hf
  · have paid := mul_nonneg (sub_nonneg.mpr ga) hf
    unfold f at paid
    linarith only [c,paid]
  · have paid := mul_nonpos_of_nonneg_of_nonpos gn hf
    unfold f at paid
    linarith only [h.first,paid]

lemma Band.symmetric (h : Band z Y T 0 B) : Y^2 < 2*z+z^2 := by
  linarith only [h.edge,mul_nonneg (sub_nonneg.mpr h.yh) (sub_nonneg.mpr h.th.le),
    mul_nonneg h.zp.le (sub_nonneg.mpr h.th.le)]

lemma grid_diff (zp : 0 < z) (gs : grid z s) (gt : grid z t) (st : s ≤ t) :
    grid z (t-s) := by
  obtain ⟨a,rfl⟩ := gs
  obtain ⟨b,rfl⟩ := gt
  have q := (mul_le_mul_iff_left₀ zp).mp st
  have p : a ≤ b := by exact_mod_cast q
  exact ⟨b-a,by rw [Nat.cast_sub p,sub_mul]⟩

lemma grid_cases (zp : 0 < z) (ge : grid z e) (m : e < 3*z) :
    e = 0 ∨ e = z ∨ e = 2*z := by
  obtain ⟨a,rfl⟩ := ge
  have h := (mul_lt_mul_iff_left₀ zp).mp m
  have h' : a < 3 := by exact_mod_cast h
  interval_cases a <;> norm_num

lemma grid_first (zp : 0 < z) (ge : grid z e) : e = 0 ∨ z ≤ e := by
  obtain ⟨a,rfl⟩ := ge
  rcases Nat.eq_zero_or_pos a with h|h
  · left
    simp [h]
  · right
    have h' : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from h)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h' zp.le


-- Exact nonnegative polynomial expansions on [lo,hi]. Each certificate
-- is a sum of monomials in Y, hi-Y and Y-lo. To obtain the coefficients,
-- divide out the forced power of Y, set w = hi-Y and evaluate successive
-- Horner lower bounds on [0,hi-lo]. Each signed term becomes a nonnegative
-- multiple of a power of w times either w or hi-lo-w.
-- Parameter choices from experiments 90176, 90226 and 90264.

set_option maxHeartbeats 4500000 in
lemma six_5_0 (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) :
    whole Y (5*Y/6) (0) (correct Y (5*Y/6) (0) (Y/6) (4*Y^2/18)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := Y^2/32+29*Y/64
  let q : ℝ := Y^2/32+29*Y/64
  let v : ℝ := -5*Y^3/16+33*Y^2/32-11*Y/6+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((2911/6400) +
        (1/32)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((2911/6400) +
        (1/32)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (2727/10648) +
        (2867/2904)*(6/11-Y) +
        (183/352)*(6/11-Y)^2 +
        (5/16)*(6/11-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((4919/11616) +
        (265/352)*(6/11-Y) +
        (5/16)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((52551611/11873968128) +
        (7582950585593/785055744000000)*(6/11-Y) +
        (2224431569563/3925278720000)*(6/11-Y)*(Y-11/200) +
        (164924399/594739200)*(6/11-Y)^2*(Y-11/200) +
        (11927/90112)*(6/11-Y)^3*(Y-11/200) +
        (5/4096)*(6/11-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((273213952050553951/56995047014400000000) +
        (71355316467221/2355167232000000)*(Y-11/200) +
        (6014485524689/11775836160000)*(6/11-Y)*(Y-11/200) +
        (176540399/594739200)*(6/11-Y)^2*(Y-11/200) +
        (11927/90112)*(6/11-Y)^3*(Y-11/200) +
        (5/4096)*(6/11-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((273213952050553951/56995047014400000000) +
        (71355316467221/2355167232000000)*(Y-11/200) +
        (6014485524689/11775836160000)*(6/11-Y)*(Y-11/200) +
        (176540399/594739200)*(6/11-Y)^2*(Y-11/200) +
        (11927/90112)*(6/11-Y)^3*(Y-11/200) +
        (5/4096)*(6/11-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((121339730795929951/56995047014400000000) +
        (69867297363221/2355167232000000)*(Y-11/200) +
        (8877004788689/11775836160000)*(6/11-Y)*(Y-11/200) +
        (164924399/594739200)*(6/11-Y)^2*(Y-11/200) +
        (11927/90112)*(6/11-Y)^3*(Y-11/200) +
        (5/4096)*(6/11-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma six_5_2 (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) :
    whole Y (5*Y/6) (5*Y^2/9) (correct Y (5*Y/6) (5*Y^2/9) (Y/6) (1*Y^2/18)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := -5*Y^3/36-125*Y^2/576+15*Y/32
  let q : ℝ := 5*Y^3/36+35*Y^2/576+15*Y/32
  let v : ℝ := -9*Y^3/16+21*Y^2/16-11*Y/6+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((1795/5808) +
        (9517/31680)*(6/11-Y) +
        (5/36)*(6/11-Y)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((1224149/2787840) +
        (1345/6336)*(Y-11/200) +
        (5/36)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (1593/5324) +
        (328/363)*(6/11-Y) +
        (69/176)*(6/11-Y)^2 +
        (9/16)*(6/11-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((157/363) +
        (191/352)*(6/11-Y) +
        (9/16)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((433279855/44898441984) +
        (10309360971050029211/451400772354048000000)*(6/11-Y) +
        (5717058732352681/18652924477440000)*(6/11-Y)*(Y-11/200) +
        (34062537855829/93264622387200)*(6/11-Y)^2*(Y-11/200) +
        (731276017/14131003392)*(6/11-Y)^3*(Y-11/200) +
        (92693125/481738752)*(6/11-Y)^4*(Y-11/200) +
        (19763/152064)*(6/11-Y)^6 +
        (25/576)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((2583555/4988715776) +
        (3799957212054319/35265685340160000)*(6/11-Y) +
        (1972734288439/16029856972800)*(6/11-Y)*(Y-11/200) +
        (2801792141/7286298624)*(6/11-Y)^2*(Y-11/200) +
        (1476693263/14131003392)*(6/11-Y)^4 +
        (92693125/481738752)*(6/11-Y)^4*(Y-11/200) +
        (19763/152064)*(6/11-Y)^6 +
        (25/576)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((219601115/44898441984) +
        (54122292866562103451/451400772354048000000)*(6/11-Y) +
        (3888012356631721/18652924477440000)*(6/11-Y)*(Y-11/200) +
        (20648020495189/93264622387200)*(6/11-Y)^2*(Y-11/200) +
        (2939245297/14131003392)*(6/11-Y)^3*(Y-11/200) +
        (92693125/481738752)*(6/11-Y)^4*(Y-11/200) +
        (19763/152064)*(6/11-Y)^6 +
        (25/576)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((297853910595571035469/993081699178905600000000) +
        (25274341463342751589/451400772354048000000)*(Y-11/200) +
        (11811643517555881/18652924477440000)*(6/11-Y)*(Y-11/200) +
        (47344699724629/93264622387200)*(6/11-Y)^2*(Y-11/200) +
        (186098417/14131003392)*(6/11-Y)^3*(Y-11/200) +
        (92693125/481738752)*(6/11-Y)^4*(Y-11/200) +
        (19763/152064)*(6/11-Y)^6 +
        (25/576)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma six_5_3 (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) :
    whole Y (5*Y/6) (5*Y^2/6) (correct Y (5*Y/6) (5*Y^2/6) (Y/6) (1*Y^2/18)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := -5*Y^3/24-49*Y^2/192+29*Y/64
  let q : ℝ := 5*Y^3/24+31*Y^2/192+29*Y/64
  let v : ℝ := -5*Y^3/8+23*Y^2/16-11*Y/6+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((1951/7744) +
        (251/660)*(6/11-Y) +
        (5/24)*(6/11-Y)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((1916741/4646400) +
        (821/2112)*(Y-11/200) +
        (5/24)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (1737/5324) +
        (1195/1452)*(6/11-Y) +
        (73/176)*(6/11-Y)^2 +
        (5/8)*(6/11-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((4415/11616) +
        (233/352)*(6/11-Y) +
        (5/8)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((3812251675/718375071744) +
        (3593791478801741903/125389103431680000000)*(6/11-Y) +
        (1512848402170213/5181367910400000)*(6/11-Y)*(Y-11/200) +
        (14658861026017/25906839552000)*(6/11-Y)^2*(Y-11/200) +
        (168137647/1308426240)*(6/11-Y)^3*(Y-11/200) +
        (13209785/26763264)*(6/11-Y)^4*(Y-11/200) +
        (33305/101376)*(6/11-Y)^6 +
        (125/1152)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((643215211/718375071744) +
        (82891888352759/7836818964480000)*(6/11-Y) +
        (1276268638079/3562190438400)*(6/11-Y)*(Y-11/200) +
        (1091084251/1619177472)*(6/11-Y)^2*(Y-11/200) +
        (172598353/1308426240)*(6/11-Y)^4 +
        (13209785/26763264)*(6/11-Y)^4*(Y-11/200) +
        (33305/101376)*(6/11-Y)^6 +
        (125/1152)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((5645323733805187929337/275856027549696000000000) +
        (5579524285170354097/125389103431680000000)*(Y-11/200) +
        (1959788220154213/5181367910400000)*(6/11-Y)*(Y-11/200) +
        (10500518882017/25906839552000)*(6/11-Y)^2*(Y-11/200) +
        (169624549/436142080)*(6/11-Y)^3*(Y-11/200) +
        (13209785/26763264)*(6/11-Y)^4*(Y-11/200) +
        (33305/101376)*(6/11-Y)^6 +
        (125/1152)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((509815155735292761337/275856027549696000000000) +
        (4969299253242546097/125389103431680000000)*(Y-11/200) +
        (3223428368122213/5181367910400000)*(6/11-Y)*(Y-11/200) +
        (22960212194017/25906839552000)*(6/11-Y)^2*(Y-11/200) +
        (163676941/3925278720)*(6/11-Y)^3*(Y-11/200) +
        (13209785/26763264)*(6/11-Y)^4*(Y-11/200) +
        (33305/101376)*(6/11-Y)^6 +
        (125/1152)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma six_6_0 (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) :
    whole Y (Y) (0) (correct Y (Y) (0) (Y/6) (4*Y^2/18)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := Y^2/64+Y/2
  let q : ℝ := Y^2/64+Y/2
  let v : ℝ := -11*Y^3/32+19*Y^2/16-2*Y+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((6411/12800) +
        (1/64)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((6411/12800) +
        (1/64)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (25/121) +
        (89/88)*(6/11-Y) +
        (5/8)*(6/11-Y)^2 +
        (11/32)*(6/11-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((7/16) +
        (27/32)*(6/11-Y) +
        (11/32)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((485603/22488576) +
        (91120272792179/392527872000000)*(6/11-Y) +
        (33524473033/59473920000)*(6/11-Y)*(Y-11/200) +
        (2794709/9011200)*(6/11-Y)^2*(Y-11/200) +
        (571/4096)*(6/11-Y)^3*(Y-11/200) +
        (11/32768)*(6/11-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1394857/67465728) +
        (269457986898937/1177583616000000)*(6/11-Y) +
        (83315043899/178421760000)*(6/11-Y)*(Y-11/200) +
        (2891509/9011200)*(6/11-Y)^2*(Y-11/200) +
        (571/4096)*(6/11-Y)^3*(Y-11/200) +
        (11/32768)*(6/11-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1394857/67465728) +
        (269457986898937/1177583616000000)*(6/11-Y) +
        (83315043899/178421760000)*(6/11-Y)*(Y-11/200) +
        (2891509/9011200)*(6/11-Y)^2*(Y-11/200) +
        (571/4096)*(6/11-Y)^3*(Y-11/200) +
        (11/32768)*(6/11-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((25453/1054152) +
        (12412363576537/1177583616000000)*(6/11-Y) +
        (140309819099/178421760000)*(6/11-Y)*(Y-11/200) +
        (2794709/9011200)*(6/11-Y)^2*(Y-11/200) +
        (571/4096)*(6/11-Y)^3*(Y-11/200) +
        (11/32768)*(6/11-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma six_6_2 (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) :
    whole Y (Y) (2*Y^2/3) (correct Y (Y) (2*Y^2/3) (Y/6) (4*Y^2/18)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := -Y^3/6-Y^2/24+13*Y/32
  let q : ℝ := Y^3/6+7*Y^2/24+13*Y/32
  let v : ℝ := -Y^3/4+21*Y^2/16-2*Y+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((1293/3872) +
        (1871/13200)*(6/11-Y) +
        (1/6)*(6/11-Y)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((8891/23232) +
        (125/264)*(Y-11/200) +
        (1/6)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (1379/5324) +
        (383/484)*(6/11-Y) +
        (159/176)*(6/11-Y)^2 +
        (1/4)*(6/11-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((793/1936) +
        (227/176)*(6/11-Y) +
        (1/4)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((94288149/19954863104) +
        (8728002695/16326706176)*(6/11-Y) +
        (162079397239/593698406400)*(6/11-Y)^2 +
        (5660323/8177664)*(6/11-Y)^2*(Y-11/200) +
        (1077775/3066624)*(6/11-Y)^3*(Y-11/200) +
        (4163/23232)*(6/11-Y)^5 +
        (19/8800)*(6/11-Y)^6 +
        (1/36)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((483664746935882629/23945835724800000000) +
        (1379669508426647/32653412352000000)*(Y-11/200) +
        (27525302049379/44527380480000)*(6/11-Y)*(Y-11/200) +
        (36898233/68147200)*(6/11-Y)^2*(Y-11/200) +
        (822223/3066624)*(6/11-Y)^3*(Y-11/200) +
        (4163/23232)*(6/11-Y)^5 +
        (19/8800)*(6/11-Y)^6 +
        (1/36)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((854034469/179593767936) +
        (943593288645097/32653412352000000)*(6/11-Y) +
        (18883081823971/44527380480000)*(6/11-Y)*(Y-11/200) +
        (197876651/204441600)*(6/11-Y)^2*(Y-11/200) +
        (1333327/3066624)*(6/11-Y)^3*(Y-11/200) +
        (4163/23232)*(6/11-Y)^5 +
        (19/8800)*(6/11-Y)^6 +
        (1/36)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1570993591/179593767936) +
        (51868984382753/3628156928000000)*(6/11-Y) +
        (11711780322211/44527380480000)*(6/11-Y)*(Y-11/200) +
        (61144697/68147200)*(6/11-Y)^2*(Y-11/200) +
        (100823/340736)*(6/11-Y)^3*(Y-11/200) +
        (4163/23232)*(6/11-Y)^5 +
        (19/8800)*(6/11-Y)^6 +
        (1/36)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma six_6_3 (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) :
    whole Y (Y) (Y^2) (correct Y (Y) (Y^2) (Y/6) (1*Y^2/18)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := -Y^3/4-19*Y^2/64+31*Y/64
  let q : ℝ := Y^3/4+13*Y^2/64+31*Y/64
  let v : ℝ := -23*Y^3/32+53*Y^2/32-2*Y+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((1921/7744) +
        (7867/17600)*(6/11-Y) +
        (1/4)*(6/11-Y)*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((135107/309760) +
        (335/704)*(Y-11/200) +
        (1/4)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (3037/10648) +
        (101/121)*(6/11-Y) +
        (169/352)*(6/11-Y)^2 +
        (23/32)*(6/11-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((1521/3872) +
        (137/176)*(6/11-Y) +
        (23/32)*(6/11-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((11273955667/478916714496) +
        (42520626907813405451/167185471242240000000)*(6/11-Y) +
        (23141737385969/767610060800000)*(6/11-Y)*(Y-11/200) +
        (3074438337021/3838050304000)*(6/11-Y)^2*(Y-11/200) +
        (336697899/1744568320)*(6/11-Y)^3*(Y-11/200) +
        (3128105/3964928)*(6/11-Y)^4*(Y-11/200) +
        (152983/281600)*(6/11-Y)^6 +
        (23/128)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((52267631657/1436750143488) +
        (6674842873477067/62694551715840000)*(6/11-Y) +
        (335296558601/1055463833600)*(6/11-Y)*(Y-11/200) +
        (457852119/479756288)*(6/11-Y)^2*(Y-11/200) +
        (290256341/1744568320)*(6/11-Y)^4 +
        (3128105/3964928)*(6/11-Y)^4*(Y-11/200) +
        (152983/281600)*(6/11-Y)^6 +
        (23/128)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((32506306601/1436750143488) +
        (76398530369307193633/501556413726720000000)*(6/11-Y) +
        (179577799399409/767610060800000)*(6/11-Y)*(Y-11/200) +
        (2282009065981/3838050304000)*(6/11-Y)^2*(Y-11/200) +
        (963652139/1744568320)*(6/11-Y)^3*(Y-11/200) +
        (3128105/3964928)*(6/11-Y)^4*(Y-11/200) +
        (152983/281600)*(6/11-Y)^6 +
        (23/128)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((33415321037/1436750143488) +
        (2675936772252125473/501556413726720000000)*(6/11-Y) +
        (386581217439729/767610060800000)*(6/11-Y)*(Y-11/200) +
        (4845393252861/3838050304000)*(6/11-Y)^2*(Y-11/200) +
        (118626859/1744568320)*(6/11-Y)^3*(Y-11/200) +
        (3128105/3964928)*(6/11-Y)^4*(Y-11/200) +
        (152983/281600)*(6/11-Y)^6 +
        (23/128)*(6/11-Y)^6*(Y-11/200)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma five_4_0 (lo : 1/10 ≤ Y) (hi : Y ≤ 5/12) :
    whole Y (4*Y/5) (0) (correct Y (4*Y/5) (0) (Y/5) (3*Y^2/15)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 29*Y/64
  let q : ℝ := 29*Y/64
  let v : ℝ := -11*Y^3/32+Y^2-9*Y/5+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((29/64)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((29/64)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (22049/55296) +
        (2933/2560)*(5/12-Y) +
        (73/128)*(5/12-Y)^2 +
        (11/32)*(5/12-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((12367/23040) +
        (137/192)*(5/12-Y) +
        (11/32)*(5/12-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((424961/163840000) +
        (9801913/1769472000)*(Y-1/10) +
        (387449/614400)*(5/12-Y)*(Y-1/10) +
        (40249/163840)*(5/12-Y)^2*(Y-1/10) +
        (121/1024)*(5/12-Y)^3*(Y-1/10)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((74883643/4246732800) +
        (39677639/1769472000)*(5/12-Y) +
        (294353/614400)*(5/12-Y)*(Y-1/10) +
        (40249/163840)*(5/12-Y)^2*(Y-1/10) +
        (121/1024)*(5/12-Y)^3*(Y-1/10)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((74883643/4246732800) +
        (39677639/1769472000)*(5/12-Y) +
        (294353/614400)*(5/12-Y)*(Y-1/10) +
        (40249/163840)*(5/12-Y)^2*(Y-1/10) +
        (121/1024)*(5/12-Y)^3*(Y-1/10)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((262017/163840000) +
        (62591161/1769472000)*(Y-1/10) +
        (485753/614400)*(5/12-Y)*(Y-1/10) +
        (40249/163840)*(5/12-Y)^2*(Y-1/10) +
        (121/1024)*(5/12-Y)^3*(Y-1/10)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma five_4_1 (lo : 1/4 ≤ Y) (hi : Y ≤ 5/9) :
    whole Y (4*Y/5) (Y/5) (correct Y (4*Y/5) (Y/5) (Y/5) (3*Y^2/15)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := Y^2/32+109*Y/320
  let q : ℝ := Y^2/8+141*Y/320
  let v : ℝ := -Y^3/8+13*Y^2/16-17*Y/10+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((223/640) +
        (1/32)*(Y-1/4)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((151/320) +
        (1/8)*(Y-1/4)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (3323/11664) +
        (493/540)*(5/9-Y) +
        (29/48)*(5/9-Y)^2 +
        (1/8)*(5/9-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((679/1620) +
        (239/288)*(5/9-Y) +
        (1/8)*(5/9-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((280588097/24186470400) +
        (1772338487/7962624000)*(5/9-Y) +
        (185692421/1194393600)*(5/9-Y)*(Y-1/4) +
        (7321067/33177600)*(5/9-Y)^2*(Y-1/4) +
        (6733/184320)*(5/9-Y)^3*(Y-1/4) +
        (1/512)*(5/9-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((619416929/24186470400) +
        (170716727/7962624000)*(5/9-Y) +
        (437033477/1194393600)*(5/9-Y)*(Y-1/4) +
        (8357867/33177600)*(5/9-Y)^2*(Y-1/4) +
        (6733/184320)*(5/9-Y)^3*(Y-1/4) +
        (1/512)*(5/9-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((219839393/24186470400) +
        (693235127/7962624000)*(5/9-Y) +
        (323037317/1194393600)*(5/9-Y)*(Y-1/4) +
        (7580267/33177600)*(5/9-Y)^2*(Y-1/4) +
        (6733/184320)*(5/9-Y)^3*(Y-1/4) +
        (1/512)*(5/9-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((505779113/24186470400) +
        (322166327/7962624000)*(5/9-Y) +
        (386126597/1194393600)*(5/9-Y)*(Y-1/4) +
        (7321067/33177600)*(5/9-Y)^2*(Y-1/4) +
        (6733/184320)*(5/9-Y)^3*(Y-1/4) +
        (1/512)*(5/9-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma five_4_2 (lo : 1/2 ≤ Y) (hi : Y ≤ 5/9) :
    whole Y (4*Y/5) (2*Y/5) (correct Y (4*Y/5) (2*Y/5) (Y/5) (1*Y^2/15)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 83*Y/320
  let q : ℝ := 3*Y^2/16+147*Y/320
  let v : ℝ := 21*Y^2/32-8*Y/5+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((83/320)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((177/320) +
        (3/16)*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (271/864) +
        (209/240)*(5/9-Y) +
        (21/32)*(5/9-Y)^2 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((33/80) +
        (27/32)*(5/9-Y)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((62597/13271040) +
        (27627703/73728000)*(5/9-Y) +
        (80793/819200)*(5/9-Y)*(Y-1/2) +
        (5229/40960)*(5/9-Y)^2*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1424299/199065600) +
        (41372389/221184000)*(5/9-Y) +
        (978251/2457600)*(5/9-Y)*(Y-1/2) +
        (5229/40960)*(5/9-Y)^2*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((223343/39813120) +
        (58565989/221184000)*(5/9-Y) +
        (373451/2457600)*(5/9-Y)*(Y-1/2) +
        (5229/40960)*(5/9-Y)^2*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1970779/199065600) +
        (4781989/221184000)*(5/9-Y) +
        (373451/2457600)*(5/9-Y)*(Y-1/2) +
        (5229/40960)*(5/9-Y)^2*(Y-1/2)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma five_5_0 (lo : 1/10 ≤ Y) (hi : Y ≤ 5/12) :
    whole Y (Y) (0) (correct Y (Y) (0) (Y/5) (3*Y^2/15)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 3*Y^2/64+31*Y/64
  let q : ℝ := 3*Y^2/64+31*Y/64
  let v : ℝ := -11*Y^3/32+19*Y^2/16-2*Y+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((313/640) +
        (3/64)*(Y-1/10)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((313/640) +
        (3/64)*(Y-1/10)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (19241/55296) +
        (609/512)*(5/12-Y) +
        (97/128)*(5/12-Y)^2 +
        (11/32)*(5/12-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((2567/4608) +
        (191/192)*(5/12-Y) +
        (11/32)*(5/12-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((847064039/13589544960) +
        (2655870877/14155776000)*(5/12-Y) +
        (139901743/157286400)*(5/12-Y)*(Y-1/10) +
        (1203107/2621440)*(5/12-Y)^2*(Y-1/10) +
        (23129/131072)*(5/12-Y)^3*(Y-1/10) +
        (99/32768)*(5/12-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((743655911/13589544960) +
        (736765597/14155776000)*(5/12-Y) +
        (131760943/157286400)*(5/12-Y)*(Y-1/10) +
        (1287587/2621440)*(5/12-Y)^2*(Y-1/10) +
        (23129/131072)*(5/12-Y)^3*(Y-1/10) +
        (99/32768)*(5/12-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((743655911/13589544960) +
        (736765597/14155776000)*(5/12-Y) +
        (131760943/157286400)*(5/12-Y)*(Y-1/10) +
        (1287587/2621440)*(5/12-Y)^2*(Y-1/10) +
        (23129/131072)*(5/12-Y)^3*(Y-1/10) +
        (99/32768)*(5/12-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((31499421107/566231040000) +
        (119734883/14155776000)*(Y-1/10) +
        (172050223/157286400)*(5/12-Y)*(Y-1/10) +
        (1203107/2621440)*(5/12-Y)^2*(Y-1/10) +
        (23129/131072)*(5/12-Y)^3*(Y-1/10) +
        (99/32768)*(5/12-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma five_5_1 (lo : 1/4 ≤ Y) (hi : Y ≤ 5/9) :
    whole Y (Y) (Y/5) (correct Y (Y) (Y/5) (Y/5) (3*Y^2/15)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 67*Y/160
  let q : ℝ := 3*Y^2/32+83*Y/160
  let v : ℝ := -3*Y^3/32+31*Y^2/32-19*Y/10+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((67/160)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((347/640) +
        (3/32)*(Y-1/4)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (221/972) +
        (437/480)*(5/9-Y) +
        (13/16)*(5/9-Y)^2 +
        (3/32)*(5/9-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((1733/4320) +
        (23/24)*(5/9-Y) +
        (3/32)*(5/9-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((10297/18662400) +
        (18365027/41472000)*(5/9-Y) +
        (100613/655360)*(5/9-Y)^2 +
        (169773/819200)*(5/9-Y)^2*(Y-1/4) +
        (963/40960)*(5/9-Y)^3*(Y-1/4)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((936793/18662400) +
        (2328706711/5308416000)*(5/9-Y) +
        (14015/131072)*(5/9-Y)*(Y-1/4) +
        (184173/819200)*(5/9-Y)^2*(Y-1/4) +
        (963/40960)*(5/9-Y)^3*(Y-1/4)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((40681/18662400) +
        (19456187/41472000)*(5/9-Y) +
        (20997/655360)*(5/9-Y)^2 +
        (169773/819200)*(5/9-Y)^2*(Y-1/4) +
        (963/40960)*(5/9-Y)^3*(Y-1/4)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1110789/262144000) +
        (16635689/5308416000)*(Y-1/4) +
        (30459/655360)*(5/9-Y)*(Y-1/4) +
        (169773/819200)*(5/9-Y)^2*(Y-1/4) +
        (963/40960)*(5/9-Y)^3*(Y-1/4)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma five_5_2 (lo : 1/2 ≤ Y) (hi : Y ≤ 5/9) :
    whole Y (Y) (2*Y/5) (correct Y (Y) (2*Y/5) (Y/5) (1*Y^2/15)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := -7*Y^2/64+59*Y/160
  let q : ℝ := 7*Y^2/64+91*Y/160
  let v : ℝ := -5*Y^3/32+29*Y^2/32-9*Y/5+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, correct]
  · calc
      0 ≤ Y * ((887/2880) +
        (7/64)*(5/9-Y)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((399/640) +
        (7/64)*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (1475/5832) +
        (4051/4320)*(5/9-Y) +
        (31/48)*(5/9-Y)^2 +
        (5/32)*(5/9-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((2639/6480) +
        (211/288)*(5/9-Y) +
        (5/32)*(5/9-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((369916693/12093235200) +
        (119916775703/429981696000)*(5/9-Y) +
        (782522629/4777574400)*(5/9-Y)*(Y-1/2) +
        (1126667/17694720)*(5/9-Y)^2*(Y-1/2) +
        (19909/589824)*(5/9-Y)^3*(Y-1/2) +
        (245/32768)*(5/9-Y)^4*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((13813885/483729408) +
        (140214053783/429981696000)*(5/9-Y) +
        (935917189/4777574400)*(5/9-Y)*(Y-1/2) +
        (1731467/17694720)*(5/9-Y)^2*(Y-1/2) +
        (19909/589824)*(5/9-Y)^3*(Y-1/2) +
        (245/32768)*(5/9-Y)^4*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((469291381/12093235200) +
        (12205521283/26873856000)*(5/9-Y) +
        (133542011/4777574400)*(5/9-Y)^2 +
        (521867/17694720)*(5/9-Y)^2*(Y-1/2) +
        (19909/589824)*(5/9-Y)^3*(Y-1/2) +
        (245/32768)*(5/9-Y)^4*(Y-1/2)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((2717887/131072000) +
        (26048231017/429981696000)*(Y-1/2) +
        (986720389/4777574400)*(5/9-Y)*(Y-1/2) +
        (1126667/17694720)*(5/9-Y)^2*(Y-1/2) +
        (19909/589824)*(5/9-Y)^3*(Y-1/2) +
        (245/32768)*(5/9-Y)^4*(Y-1/2)) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma four_3_0 (lo : 1/6 ≤ Y) (hi : Y ≤ 8/15) :
    whole Y (3*Y/4) (0) (exactCut Y (3*Y/4) (0) ((Y+1/4)*Y/4)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := Y^2/64+27*Y/64
  let q : ℝ := Y^2/64+27*Y/64
  let v : ℝ := -9*Y^3/32+29*Y^2/32-7*Y/4+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, exactCut]
  · calc
      0 ≤ Y * ((163/384) +
        (1/64)*(Y-1/6)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((163/384) +
        (1/64)*(Y-1/6)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (317/1125) +
        (307/300)*(8/15-Y) +
        (73/160)*(8/15-Y)^2 +
        (9/32)*(8/15-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((389/800) +
        (51/80)*(8/15-Y) +
        (9/32)*(8/15-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((4108081861/132710400000) +
        (13255007/294912000)*(Y-1/6) +
        (10320311/29491200)*(8/15-Y)*(Y-1/6) +
        (187489/983040)*(8/15-Y)^2*(Y-1/6) +
        (3073/32768)*(8/15-Y)^3*(Y-1/6) +
        (9/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((931081861/132710400000) +
        (16713887/294912000)*(Y-1/6) +
        (9367031/29491200)*(8/15-Y)*(Y-1/6) +
        (196129/983040)*(8/15-Y)^2*(Y-1/6) +
        (3073/32768)*(8/15-Y)^3*(Y-1/6) +
        (9/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((931081861/132710400000) +
        (16713887/294912000)*(Y-1/6) +
        (9367031/29491200)*(8/15-Y)*(Y-1/6) +
        (196129/983040)*(8/15-Y)^2*(Y-1/6) +
        (3073/32768)*(8/15-Y)^3*(Y-1/6) +
        (9/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((175081861/132710400000) +
        (8143007/294912000)*(Y-1/6) +
        (15864311/29491200)*(8/15-Y)*(Y-1/6) +
        (187489/983040)*(8/15-Y)^2*(Y-1/6) +
        (3073/32768)*(8/15-Y)^3*(Y-1/6) +
        (9/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma four_4_0 (lo : 1/6 ≤ Y) (hi : Y ≤ 8/15) :
    whole Y (Y) (0) (exactCut Y (Y) (0) ((Y+1/4)*Y/4)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 3*Y^2/64+31*Y/64
  let q : ℝ := 3*Y^2/64+31*Y/64
  let v : ℝ := -11*Y^3/32+19*Y^2/16-2*Y+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, exactCut]
  · calc
      0 ≤ Y * ((63/128) +
        (3/64)*(Y-1/6)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((63/128) +
        (3/64)*(Y-1/6)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (739/3375) +
        (77/75)*(8/15-Y) +
        (51/80)*(8/15-Y)^2 +
        (11/32)*(8/15-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((3209/7200) +
        (439/480)*(8/15-Y) +
        (11/32)*(8/15-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((17484461/518400000) +
        (8583751/147456000)*(8/15-Y) +
        (6905441/14745600)*(8/15-Y)*(Y-1/6) +
        (189559/491520)*(8/15-Y)^2*(Y-1/6) +
        (365/2048)*(8/15-Y)^3*(Y-1/6) +
        (99/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((17030861/518400000) +
        (1479271/147456000)*(8/15-Y) +
        (7428161/14745600)*(8/15-Y)*(Y-1/6) +
        (205399/491520)*(8/15-Y)^2*(Y-1/6) +
        (365/2048)*(8/15-Y)^3*(Y-1/6) +
        (99/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((17030861/518400000) +
        (1479271/147456000)*(8/15-Y) +
        (7428161/14745600)*(8/15-Y)*(Y-1/6) +
        (205399/491520)*(8/15-Y)^2*(Y-1/6) +
        (365/2048)*(8/15-Y)^3*(Y-1/6) +
        (99/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((1932629923/66355200000) +
        (495449/147456000)*(Y-1/6) +
        (11347841/14745600)*(8/15-Y)*(Y-1/6) +
        (189559/491520)*(8/15-Y)^2*(Y-1/6) +
        (365/2048)*(8/15-Y)^3*(Y-1/6) +
        (99/32768)*(8/15-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma four_3_1 (lo : 1/3 ≤ Y) (hi : Y ≤ 4/7) :
    whole Y (3*Y/4) (Y/4) (exactCut Y (3*Y/4) (Y/4) ((2*Y-49/100)*Y/4)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 4*Y^2/125+38*Y/125
  let q : ℝ := 147*Y^2/1000+429*Y/1000
  let v : ℝ := -111*Y^3/1000+739*Y^2/1000-13*Y/8+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, exactCut]
  · calc
      0 ≤ Y * ((118/375) +
        (4/125)*(Y-1/3)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((239/500) +
        (147/1000)*(Y-1/3)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (25041/85750) +
        (43569/49000)*(4/7-Y) +
        (3841/7000)*(4/7-Y)^2 +
        (111/1000)*(4/7-Y)^3 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((989/2450) +
        (2769/3500)*(4/7-Y) +
        (111/1000)*(4/7-Y)^2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((101592149/450187500000) +
        (62830753/42875000000)*(Y-1/3) +
        (10072054747/18375000000)*(4/7-Y)^2 +
        (168867073/875000000)*(4/7-Y)^2*(Y-1/3) +
        (758001/25000000)*(4/7-Y)^3*(Y-1/3) +
        (16317/7812500)*(4/7-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((52548631/112546875000) +
        (1896456439/21437500000)*(Y-1/3) +
        (1824362497/18375000000)*(4/7-Y)^2 +
        (197421823/875000000)*(4/7-Y)^2*(Y-1/3) +
        (758001/25000000)*(4/7-Y)^3*(Y-1/3) +
        (16317/7812500)*(4/7-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((66480149/450187500000) +
        (793028939/21437500000)*(Y-1/3) +
        (3745153747/18375000000)*(4/7-Y)^2 +
        (175083073/875000000)*(4/7-Y)^2*(Y-1/3) +
        (758001/25000000)*(4/7-Y)^3*(Y-1/3) +
        (16317/7812500)*(4/7-Y)^5) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((88313149/450187500000) +
        (57559939/21437500000)*(Y-1/3) +
        (3008557747/18375000000)*(4/7-Y)^2 +
        (168867073/875000000)*(4/7-Y)^2*(Y-1/3) +
        (758001/25000000)*(4/7-Y)^3*(Y-1/3) +
        (16317/7812500)*(4/7-Y)^5) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma four_4_1 (lo : 1/3 ≤ Y) (hi : Y ≤ 1/2) :
    whole Y (Y) (Y/4) (exactCut Y (Y) (Y/4) ((2*Y-49/100)*Y/4)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := 3*Y^2/64+45*Y/128
  let q : ℝ := 3*Y^2/16+61*Y/128
  let v : ℝ := 57*Y^2/64-15*Y/8+1
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, exactCut]
  · calc
      0 ≤ Y * ((47/128) +
        (3/64)*(Y-1/3)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((69/128) +
        (3/16)*(Y-1/3)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (73/256) +
        (63/64)*(1/2-Y) +
        (57/64)*(1/2-Y)^2 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y * ((31/64) +
        (9/8)*(1/2-Y)) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((9971/1638400) +
        (7008933/13107200)*(1/2-Y) +
        (313233/262144)*(1/2-Y)^2 +
        (40779/131072)*(1/2-Y)^2*(Y-1/3) +
        (513/16384)*(1/2-Y)^4) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((7339/1638400) +
        (4117797/13107200)*(1/2-Y) +
        (78225/262144)*(1/2-Y)^2 +
        (40779/131072)*(1/2-Y)^2*(Y-1/3) +
        (513/16384)*(1/2-Y)^4) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((13939/1638400) +
        (4828197/13107200)*(1/2-Y) +
        (143889/262144)*(1/2-Y)^2 +
        (40779/131072)*(1/2-Y)^2*(Y-1/3) +
        (513/16384)*(1/2-Y)^4) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ Y^2 * ((13939/1638400) +
        (373797/13107200)*(1/2-Y) +
        (161169/262144)*(1/2-Y)^2 +
        (40779/131072)*(1/2-Y)^2*(Y-1/3) +
        (513/16384)*(1/2-Y)^4) := by positivity
      _ = _ := by ring

set_option maxHeartbeats 4500000 in
lemma four_5_1 (lo : 1/2 ≤ Y) (hi : Y ≤ 4/7) :
    whole Y (-Y+1) (Y/4) (exactCut Y (-Y+1) (Y/4) ((2*Y-49/100)*Y/4)) := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have wl := sub_nonneg.mpr lo
  have wh := sub_nonneg.mpr hi
  let p : ℝ := -Y/10+83/350
  let q : ℝ := 2*Y/25+171/700
  let v : ℝ := 2*Y/25+171/700
  apply lift_plane (p := p) (q := q) (r := v)
  all_goals simp only [p, q, v, intercept, ColoringTerminalPlane.slope, exactCut]
  · calc
      0 ≤ (9/50) +
        (1/10)*(4/7-Y) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (199/700) +
        (2/25)*(Y-1/2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (199/700) +
        (2/25)*(Y-1/2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (6/25) +
        (3/50)*(4/7-Y) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (11851059/5488000000) +
        (1758619/2744000000)*(Y-1/2) +
        (159494427/196000000)*(4/7-Y)*(Y-1/2) +
        (10734707/2800000)*(4/7-Y)^2*(Y-1/2) +
        (45/16)*(4/7-Y)^3*(Y-1/2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (5584017/2744000000) +
        (32564297/1372000000)*(Y-1/2) +
        (55613801/98000000)*(4/7-Y)*(Y-1/2) +
        (3577041/1400000)*(4/7-Y)^2*(Y-1/2) +
        (15/8)*(4/7-Y)^3*(Y-1/2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (4262417/2744000000) +
        (5045897/1372000000)*(Y-1/2) +
        (52791401/98000000)*(4/7-Y)*(Y-1/2) +
        (3577041/1400000)*(4/7-Y)^2*(Y-1/2) +
        (15/8)*(4/7-Y)^3*(Y-1/2) := by positivity
      _ = _ := by ring
  · calc
      0 ≤ (4262417/2744000000) +
        (5045897/1372000000)*(Y-1/2) +
        (52791401/98000000)*(4/7-Y)*(Y-1/2) +
        (3577041/1400000)*(4/7-Y)^2*(Y-1/2) +
        (15/8)*(4/7-Y)^3*(Y-1/2) := by positivity
      _ = _ := by ring
lemma six (lo : 11/200 ≤ Y) (hi : Y ≤ 6/11) (tl : 5*Y/6 ≤ T) (tu : T ≤ Y)
    (en : 0 ≤ e) (eu : e ≤ Y*T)
    (bounds : ∀ G, 0 ≤ G → G ≤ Y/6 → B ≤ correct Y T e (Y/6) G) :
    whole Y T e B := by
  have yn : 0 ≤ Y := by linarith only [lo]
  have yh : Y ≤ 1 := by linarith only [hi]
  have gl : 4*Y^2/18 ≤ Y/6 := by
    linarith only [mul_nonneg yn (show 0 ≤ 3/4-Y by linarith only [hi])]
  have gu : 1*Y^2/18 ≤ Y/6 := by linarith only [gl,sq_nonneg Y]
  have h52 := six_5_2 lo hi
  have h62 := six_6_2 lo hi
  have h52' : whole Y (5*Y/6) (5*Y^2/9) (correct Y (5*Y/6) (5*Y^2/9) (Y/6) (4*Y^2/18)) := by
    apply h52.reduce
    unfold correct
    linarith only [show 0 ≤ Y^4 by positivity]
  have h62' : whole Y Y (2*Y^2/3) (correct Y Y (2*Y^2/3) (Y/6) (1*Y^2/18)) := by
    apply h62.reduce
    unfold correct
    linarith only [mul_nonneg (show 0 ≤ Y^3 by positivity) (sub_nonneg.mpr yh)]
  rcases le_total e (2*Y/3*T) with h|h
  · apply whole.reduce _ (bounds (4*Y^2/18) (by positivity) gl)
    apply interpolateE en h
    · exact interpolateCons tl tu (six_5_0 lo hi) (six_6_0 lo hi)
    · apply interpolateRatio yh (by positivity) tl tu
      · rw [show 2*Y/3*(5*Y/6) = 5*Y^2/9 by ring]
        exact h52'
      · rw [show 2*Y/3*Y = 2*Y^2/3 by ring]
        exact h62
  · apply whole.reduce _ (bounds (1*Y^2/18) (by positivity) gu)
    apply interpolateE h eu
    · apply interpolateRatio yh (by positivity) tl tu
      · rw [show 2*Y/3*(5*Y/6) = 5*Y^2/9 by ring]
        exact h52
      · rw [show 2*Y/3*Y = 2*Y^2/3 by ring]
        exact h62'
    · apply interpolateRatio yh yn tl tu
      · rw [show Y*(5*Y/6) = 5*Y^2/6 by ring]
        exact six_5_3 lo hi
      · rw [show Y*Y = Y^2 by ring]
        exact six_6_3 lo hi

lemma Band.six (h : Band z Y T e B) (size : 6*z ≤ Y) (lo : 11/200 ≤ Y) :
    whole Y T e B := by
  apply ColoringResidual.six lo (by linarith only [h.tl,h.tu,size])
    (by linarith only [h.tl,size]) h.th.le h.en
  · exact h.eu.le.trans (mul_le_mul_of_nonneg_left h.tl.le h.yp.le)
  · intro G gn ga
    exact h.budget (by linarith only [size]) gn ga

lemma Band.five (h : Band z Y T e B) (ge : grid z e) (size : Y = 5*z) (lo : 1/10 ≤ Y) :
    whole Y T e B := by
  have yn := h.yp.le
  have hi : Y ≤ 5/9 := by linarith only [h.tl,h.tu,size]
  have tl : 4*Y/5 ≤ T := by linarith only [h.tl,size]
  have eu : e < 4*Y*z := by
    linarith only [h.eu,congrArg (fun x : ℝ => Y*x) size]
  have sz : z ≤ Y/5 := by linarith only [size]
  have gl : 3*Y^2/15 ≤ Y/5 := by linarith only [mul_nonneg yn (sub_nonneg.mpr h.yh)]
  have gu : 1*Y^2/15 ≤ Y/5 := by linarith only [gl,sq_nonneg Y]
  have ez : e < 3*z := by linarith only [eu,mul_le_mul_of_nonneg_right hi h.zp.le,h.zp]
  rcases grid_cases h.zp ge ez with rfl|e1|e2
  · have l : Y ≤ 5/12 := by
      apply le_of_mul_le_mul_right _ h.yp
      have p := h.symmetric
      rw [show z = Y/5 by linarith only [size]] at p
      linarith only [p]
    exact (interpolateCons tl h.th.le (five_4_0 lo l) (five_5_0 lo l)).reduce
      (h.budget sz (by positivity) gl)
  · have l : 1/4 ≤ Y := by
      apply le_of_mul_le_mul_right _ h.zp
      linarith only [eu,e1]
    apply whole.reduce _ (h.budget sz (by positivity) gl)
    rw [show e = Y/5 by linarith only [size,e1]]
    exact interpolateCons tl h.th.le (five_4_1 l hi) (five_5_1 l hi)
  · have l : 1/2 ≤ Y := by
      apply le_of_mul_le_mul_right _ h.zp
      linarith only [eu,e2]
    apply whole.reduce _ (h.budget sz (by positivity) gu)
    rw [show e = 2*Y/5 by linarith only [size,e2]]
    exact interpolateCons tl h.th.le (five_4_2 l hi) (five_5_2 l hi)

lemma Band.four (h : Band z Y T e B) (ge : grid z e) (size : Y = 4*z) (lo : 1/6 ≤ Y) :
    whole Y T e B := by
  have yn := h.yp.le
  have hi : Y ≤ 4/7 := by linarith only [h.tl,h.tu,size]
  have tl : 3*Y/4 ≤ T := by linarith only [h.tl,size]
  have eu : e < 3*Y*z := by
    linarith only [h.eu,congrArg (fun x : ℝ => Y*x) size]
  have ez : e < 2*z := by linarith only [eu,mul_le_mul_of_nonneg_right hi h.zp.le,h.zp]
  rcases grid_cases h.zp ge (by linarith only [ez,h.zp]) with e0|e1|e2
  · subst e
    have l : Y ≤ 8/15 := by
      apply le_of_mul_le_mul_right _ h.yp
      have p := h.symmetric
      rw [show z = Y/4 by linarith only [size]] at p
      linarith only [p]
    have gl : (Y+1/4)*Y/4 ≤ Y/4 := by
      linarith only [mul_nonneg yn (show 0 ≤ 3/4-Y by linarith only [hi])]
    exact (interpolateExact tl h.th.le (four_3_0 lo l) (four_4_0 lo l)).reduce
      (h.budget4 size (by positivity) gl)
  · have l : 1/3 ≤ Y := by
      apply le_of_mul_le_mul_right _ h.zp
      linarith only [eu,e1]
    have gl : (2*Y-49/100)*Y/4 ≤ Y/4 := by
      linarith only [mul_nonneg yn (show 0 ≤ 1-(2*Y-49/100) by linarith only [hi])]
    have gg : 0 ≤ 2*Y-49/100 := by linarith only [l]
    apply whole.reduce _ (h.budget4 size (by positivity) gl)
    rw [show e = Y/4 by linarith only [size,e1]]
    rcases le_total Y (1/2) with t|t
    · exact interpolateExact tl h.th.le (four_3_1 l hi) (four_4_1 l t)
    exact interpolateExact tl (by linarith only [h.tu]) (four_3_1 l hi) (four_5_1 t hi)
  · exact False.elim (ez.ne e2)


-- Analytic plane at very small lengths. The vertex opposite the residual
-- singleton coordinates is controlled by the square of the grid distance.
def smallJ (Y T e A : ℝ) :=
  -(1+A/4)*(Y-T)^2+((10/7)*(Y+T)-2*Y)*(Y*T)-(51/196)*(Y*T)^2 +
    e*((Y-T)-2*Y^2-(10/7)*(1/2-Y)*(Y*T))-((1/2-Y)^2+(1-A)/4)*e^2

lemma smallJ_nonneg {A : ℝ}
    (yn : 0 ≤ Y) (yh : Y ≤ 11/200) (tl : 5*Y/6 ≤ T) (th : T ≤ Y)
    (en : 0 ≤ e) (eu : e ≤ Y*T) (an : 0 ≤ A) (au : A ≤ 2*Y)
    (small : (Y-T)^2+4*Y^2*e ≤ 12/25*Y^3) :
    0 ≤ smallJ Y T e A := by
  have mt : Y*T ≤ Y^2 := by linarith only [mul_le_mul_of_nonneg_left th yn]
  have ml : 5/6*Y^2 ≤ Y*T := by linarith only [mul_le_mul_of_nonneg_left tl yn]
  have mn : 0 ≤ Y*T := by linarith only [ml,sq_nonneg Y]
  have sy := mul_nonneg yn (sub_nonneg.mpr yh)
  have gain : 3/5*Y ≤ 10/7*(Y+T)-2*Y-(51/196)*(Y*T) := by
    linarith only [yn,tl,mt,sy]
  have block : Y^3/2 ≤ ((10/7)*(Y+T)-2*Y)*(Y*T)-(51/196)*(Y*T)^2 := by
    linarith only [mul_le_mul_of_nonneg_right gain mn,mul_le_mul_of_nonneg_left ml yn]
  have cost : -(25/6)*Y^2 ≤ (Y-T)-2*Y^2-(10/7)*(1/2-Y)*(Y*T)-e/2 := by
    linarith only [th,eu,mt,mul_nonneg yn mn,sq_nonneg Y]
  have sq : (1/2-Y)^2+(1-A)/4 ≤ 1/2 := by
    linarith only [an,sy,yn]
  have co : 1+A/4 ≤ 25/24 := by linarith only [yh,au]
  unfold smallJ
  linarith only [block,mul_le_mul_of_nonneg_right cost en,
    mul_le_mul_of_nonneg_right sq (sq_nonneg e),
    mul_le_mul_of_nonneg_right co (sq_nonneg (Y-T)),small]

set_option maxHeartbeats 1600000 in
lemma small_plane (yn : 0 ≤ Y) (yh : Y ≤ 11/200)
    (tl : 5*Y/6 ≤ T) (th : T ≤ Y) (en : 0 ≤ e) (eu : e ≤ Y*T)
    (small : (Y-T)^2+4*Y^2*e ≤ 12/25*Y^3) :
    whole Y T e ((1-Y+e)*(1-Y)*T) := by
  let W : ℝ := 17/14*(Y*T)+(1/2-Y)*e
  let A : ℝ := Y+T-W
  let p : ℝ := (Y+T-e)/4
  let q : ℝ := (Y+T+e)/4
  let v : ℝ := 1-A
  have tn : 0 ≤ T := by linarith only [yn,tl]
  have mt : Y*T ≤ Y^2 := by linarith only [mul_le_mul_of_nonneg_left th yn]
  have mn := mul_nonneg yn tn
  have sy := mul_nonneg yn (sub_nonneg.mpr yh)
  have wn : 0 ≤ W :=
    add_nonneg (mul_nonneg (by norm_num) mn)
      (mul_nonneg (by linarith only [yh]) en)
  have wu : W ≤ Y/2 := by
    unfold W
    linarith only [eu,mt,sy,mul_nonneg yn en,yn]
  have al : (Y+T)/2 ≤ A := by unfold A; linarith only [tn,wu]
  have an : 0 ≤ A := by linarith only [yn,tn,al]
  have au : A ≤ 2*Y := by unfold A; linarith only [wn,th]
  have pn : 0 ≤ p := by unfold p; linarith only [yn,tn,eu,mt,sy]
  have qn : 0 ≤ q := by unfold q; positivity
  have vn : 0 ≤ v := by unfold v; linarith only [au,yh]
  have sm : 0 ≤ 1-p-q-v := by unfold p q v; linarith only [al]
  have cost := smallJ_nonneg yn yh tl th en eu an au small
  have bo : 0 ≤ (1/14-Y)*(Y*T)+(Y-T)^2/8+e*(2*Y-(1-Y)*T)-e^2/8 := by
    have h : 0 ≤ 2*Y-(1-Y)*T-e/8 := by linarith only [th,eu,mn,yn]
    linarith only [sq_nonneg (Y-T),mul_nonneg en h,
      mul_nonneg (show 0 ≤ 1/14-Y by linarith only [yh]) mn]
  have bm : 0 ≤ Y*T/14+5*(Y-T)^2/8-W*(Y+T)/2+2*Y*e-e^2/8-A*e/2 := by
    have g : 0 ≤ 2*Y-e/8-A/2-Y*(1/2-Y) := by
      linarith only [au,eu,mt,yn,sq_nonneg Y]
    have u := mul_nonneg (show 0 ≤ 1/14-(17/14)*Y by linarith only [yh]) mn
    have w := mul_nonneg wn (sub_nonneg.mpr th)
    unfold W at w ⊢
    linarith only [u,w,mul_nonneg g en,sq_nonneg (Y-T)]
  have bp : 0 ≤ Y*T/14+5*(Y-T)^2/8-W*(Y+T)/2+2*Y*e-e^2/8+A*e/2 := by
    linarith only [bm,mul_nonneg an en]
  apply lift_plane pn qn vn sm
  · refine (add_nonneg cost bo).trans_eq ?_
    dsimp [intercept,p,q,v,smallJ,A,W]
    ring
  · refine (add_nonneg cost bp).trans_eq ?_
    dsimp [intercept,ColoringTerminalPlane.slope,p,q,v,smallJ,A,W]
    ring
  · refine (add_nonneg cost bm).trans_eq ?_
    dsimp [intercept,ColoringTerminalPlane.slope,p,q,v,smallJ,A,W]
    ring
  · refine cost.trans_eq ?_
    dsimp [intercept,ColoringTerminalPlane.slope,p,q,v,smallJ,A,W]
    ring

lemma Band.small (h : Band z Y T e B) (size : 6*z ≤ Y) (yh : Y ≤ 11/200)
    (small : (Y-T)^2+4*Y^2*e ≤ 12/25*Y^3) :
    whole Y T e B := by
  have eu := h.eu.le.trans (mul_le_mul_of_nonneg_left h.tl.le h.yp.le)
  exact (small_plane h.yp.le yh (by linarith only [h.tl,size]) h.th.le h.en eu small).reduce h.first

lemma Band.small_asym (h : Band z Y T e B) (size : 6*z ≤ Y) (yh : Y ≤ 11/200)
    (big : z ≤ e) : whole Y T e B := by
  apply h.small size yh
  have ey : e ≤ Y^2 := by linarith only [h.eu,mul_nonneg h.yp.le h.zp.le]
  have d1 : 0 ≤ Y^2-(Y-T) := by linarith only [ey,big,h.tl]
  have d2 : 0 ≤ Y^2+(Y-T) := by linarith only [h.th,sq_nonneg Y]
  linarith only [mul_nonneg d1 d2,mul_le_mul_of_nonneg_left ey (sq_nonneg Y),
    mul_nonneg (pow_nonneg h.yp.le 3) (sub_nonneg.mpr yh),pow_nonneg h.yp.le 3]

lemma Band.small_sym (h : Band z Y T 0 B) (size : 6*z ≤ Y) (yh : Y ≤ 11/200)
    (small : z ≤ 294/100*Y^2) : whole Y T 0 B := by
  apply h.small size yh
  have d1 : 0 ≤ 294/100*Y^2-(Y-T) := by linarith only [h.tl,small]
  have d2 : 0 ≤ 294/100*Y^2+(Y-T) := by linarith only [h.th,sq_nonneg Y]
  linarith only [mul_nonneg d1 d2,
    mul_nonneg (pow_nonneg h.yp.le 3) (sub_nonneg.mpr yh),pow_nonneg h.yp.le 3]


-- Direct quadratic bound replacing optimization over the singleton masses.
-- The cases compare the square of their sum with τ. The same estimate
-- works for all residual counts as soon as 4*z ≤ Y and 3*Y^2 ≤ 2*z.
lemma change_top {U τ : ℝ}
    (un : 0 ≤ U) (uq : U ≤ Q) (qh : Q ≤ H) (tn : 0 ≤ τ) (tz : 3*τ ≤ 4*z) :
    2*H^2*τ-τ^2 ≤ 4*H*(z*(H-Q)+Q*U^2/4+(Q-U)*τ/2) := by
  have hn := un.trans (uq.trans qh)
  have hh := sub_nonneg.mpr qh
  have d := mul_nonneg (mul_nonneg hn hh) (sub_nonneg.mpr tz)
  rcases le_total (U^2) τ with h|h
  · linarith only [sq_nonneg (H*U-τ),mul_nonneg (mul_nonneg hn hh) (sub_nonneg.mpr h),d]
  have hl := sub_nonneg.mpr (uq.trans qh)
  have hp := sub_nonneg.mpr h
  linarith only [sq_nonneg (U^2-τ),mul_nonneg (mul_nonneg hl un) hp,
    mul_nonneg (sq_nonneg (H-U)) tn,
    mul_nonneg (mul_nonneg hn (sub_nonneg.mpr uq)) hp,d]

lemma top_floor (yn : 0 ≤ Y) (yh : Y ≤ 1/6) (sz : 4*z ≤ Y)
    (hn : 0 ≤ T) (tl : Y-z ≤ T) :
    4*(Y-z+T)*((Y-z/4)*(Y*T)) ≤
      2*(Y-z+T)^2*(Y*T*(2-Y))-(Y*T*(2-Y))^2 := by
  have q : 0 ≤ Y-z+T := by linarith only [yn,sz,hn]
  have r : 0 ≤ 1/16-Y/4-Y^2/8 := by
    linarith only [yh,mul_nonneg yn (sub_nonneg.mpr yh)]
  have b : Y-z/4 ≤ (Y-z)*(2-Y)-Y*(2-Y)^2/8 := by
    linarith only [mul_nonneg yn r,
      mul_nonneg (show 0 ≤ Y/4-z by linarith only [sz])
        (show 0 ≤ 7/4-Y by linarith only [yh])]
  have l : 0 ≤ 2*(Y-z+T)-(2-Y)*Y/2 := by linarith only [sz,yn,hn,sq_nonneg Y]
  have gap := mul_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr tl) (mul_nonneg yn hn))
      (show 0 ≤ 2-Y by linarith only [yh])) l
  linarith only [gap,mul_le_mul_of_nonneg_right b (mul_nonneg q (mul_nonneg yn hn))]

lemma Band.pay_delta (h : Band z Y T 0 B) :
    z*(Y*T)/4 ≤ (z^2-(Y-T)^2)/2 + ((1-Y)^2*T-B) := by
  have corr : z*(Y*T-2*(T-(Y-z))) ≤ (1-Y)^2*T-B := by
    have b := h.budget (le_refl z) h.zp.le (le_refl z)
    unfold correct at b
    linarith only [b]
  linarith only [corr,h.first,
    mul_nonneg (sub_nonneg.mpr h.th.le) (sub_nonneg.mpr h.tl.le)]

lemma Band.shift_term (h : Band z Y T 0 B) (sz : 4*z ≤ Y) (yh : Y ≤ 1/6)
    (mesh : 3*Y^2 ≤ 2*z) {U : ℝ}
    (un : 0 ≤ U) (uq : U ≤ Q) (qh : Q ≤ Y-z+T) :
    (Y-z/4)*(Y*T) ≤ z*(Y-z+T-Q)+Q*U^2/4+(Q-U)*(Y*T*(2-Y))/2 := by
  have yp := h.yp
  have tp := h.tp
  have τn : 0 ≤ Y*T*(2-Y) :=
    mul_nonneg (mul_nonneg yp.le tp.le) (by linarith only [yh])
  have tx : 3*(Y*T*(2-Y)) ≤ 4*z := by
    linarith only [mesh,mul_nonneg yp.le (sub_nonneg.mpr h.th.le),
      mul_nonneg (sq_nonneg Y) tp.le]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(Y-z+T) by linarith only [sz,yp,tp])
  exact (top_floor yp.le yh sz tp.le h.tl.le).trans (change_top un uq qh τn tx)

set_option maxHeartbeats 700000 in
lemma Band.away (h : Band z Y T 0 B) (sz : 4*z ≤ Y) (yh : Y ≤ 1/6)
    (mesh : 3*Y^2 ≤ 2*z)
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (away : 1-Y-T+z ≤ R) :
    0 ≤ slack (Y-0) Y (1-T) B P Q R := by
  have pay := h.shift_term sz yh mesh (add_nonneg pn qn)
    (show P+Q ≤ 1-R by linarith only [sm]) (by linarith only [away])
  have delta : 0 ≤ (1-Y)^2*T-B := by linarith only [h.first]
  have diff := mul_nonneg (show 0 ≤ 1+R by linarith only [rn]) (sq_nonneg (P-Q))
  have cost := mul_nonneg (sub_nonneg.mpr sm) delta
  unfold slack
  linarith only [pay,h.pay_delta,diff,cost,sq_nonneg (Y-z+T-(1-R))]


lemma Band.narrow (h : Band z Y T e B) (gy : grid z Y) (ge : grid z e) (size : 4*z ≤ Y)
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (bad : slack (Y-e) Y (1-T) B P Q R < 0) :
    e = 0 ∧ Y < 1/6 ∧ 3*Y^2 < 2*z ∧ R < 1-Y-T+z := by
  have fail : ¬ whole Y T e B := fun c => bad.not_ge (c P Q R pn qn rn sm)
  have rng : e = 0 ∧ Y < 1/6 ∧ 3*Y^2 < 2*z := by
    rcases le_or_gt (6*z) Y with big|tiny
    · have yh := lt_of_not_ge (fun high => fail (h.six big high))
      rcases grid_first h.zp ge with eq|large
      · subst e
        have low := lt_of_not_ge (fun low => fail (h.small_sym big yh.le low))
        exact ⟨rfl,by linarith only [yh],by linarith only [low,sq_nonneg Y]⟩
      · exact False.elim (fail (h.small_asym big yh.le large))
    have g4 : grid z (4*z) := ⟨4,by norm_num⟩
    have ng := grid_diff h.zp g4 gy size
    have wide : Y-4*z < 3*z := by linarith only [tiny,h.zp]
    have yh : Y < 1/6 ∧ 3*Y^2 < 2*z := by
      rcases grid_cases h.zp ng wide with hz|hz|hz
      · have cut := lt_of_not_ge (fun lo => fail (h.four ge (by linarith only [hz]) lo))
        exact ⟨cut,by linarith only [mul_lt_mul_of_pos_left cut h.yp,hz]⟩
      · have cut := lt_of_not_ge (fun lo => fail (h.five ge (by linarith only [hz]) lo))
        exact ⟨by linarith only [cut],by
          linarith only [mul_lt_mul_of_pos_left cut h.yp,hz,h.zp]⟩
      · exact False.elim (by linarith only [hz,tiny])
    rcases grid_first h.zp ge with eq|large
    · exact ⟨eq,yh⟩
    · exact False.elim (by linarith only [large,h.eu,yh.2,h.zp,mul_nonneg h.yp.le h.zp.le])
  obtain ⟨rfl,yh,zbig⟩ := rng
  exact ⟨rfl,yh,zbig,lt_of_not_ge (fun away =>
    bad.not_ge (h.away size yh.le zbig.le pn qn rn sm away))⟩

lemma narrow (zp : 0 < z) (gs : grid z s) (gt : grid z t) (st : s ≤ t) (tu : t ≤ u)
    (test : tests z E s t u) (gj : grid z j) (sj : j+z ≤ s)
    (tl : 1-z < (1-t+j)+(1-u+j)) (th : (1-t+j)+(1-u+j) < 1)
    (gap : 1-s+j+(1-t+j)*(1-u+j) < 1-z)
    (edge : 1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)))
    (size : 4*z ≤ t-j)
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (bad : (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E <
      1-P^2-Q^2-R^2+2*P*Q*R) :
    s = t ∧ t-j < 1/6 ∧ 3*(t-j)^2 < 2*z ∧ R < u-t+z := by
  have h := band_of_tests zp st tu test gj sj tl th gap edge
  have gy := grid_diff zp gj gt (by linarith only [sj,st,zp])
  have ge := grid_diff zp gs gt st
  obtain ⟨eq,yh,mesh,v⟩ := h.narrow gy ge size pn qn rn sm (by
    unfold slack
    linarith only [bad])
  exact ⟨by linarith only [eq],yh,mesh,by linarith only [v]⟩

-- If each intersection of the longest row with a shorter one is at
-- most j+z then only the case of two disjoint intersections survives.
lemma equal_pair {k l p h : ℝ}
    (zp : 0 < z) (en : 0 ≤ E) (gt : grid z t) (gj : grid z j)
    (f : Band z (t-j) (1-u+j) 0 (E+j))
    (gu : grid z u) (gp : grid z p) (pu : p ≤ u)
    (small : p < u-t+z) (eq : u = p+k+l-h)
    (kcap : k ≤ j+z) (lcap : l ≤ j+z) (hn : 0 ≤ h) :
    t = 2*(j+z) ∧ k = j+z ∧ l = j+z ∧ h = 0 := by
  have emax : j < t-j-z := by
    linarith only [en,f.first,f.gap,
      mul_nonneg (mul_nonneg f.yp.le (sub_nonneg.mpr f.yh)) f.tp.le]
  have g₁ : grid z (j+j+z) := (gj.add gj).add ⟨1,by simp⟩
  have tlo : 2*(j+z) ≤ t := by
    have g₂ := grid_diff zp g₁ gt (by linarith only [emax])
    rcases grid_first zp g₂ with g|g <;> linarith only [g,emax]
  have fit : t ≤ u-p := by
    by_contra! lt
    have g₃ := grid_diff zp (grid_diff zp gp gu pu) gt lt.le
    rcases grid_first zp g₃ with g|g <;> linarith only [g,small,lt]
  constructor
  · linarith only [kcap,lcap,hn,eq,tlo,fit]
  exact ⟨by linarith only [kcap,lcap,hn,eq,tlo,fit],
    by linarith only [kcap,lcap,hn,eq,tlo,fit],by linarith only [kcap,lcap,hn,eq,tlo,fit]⟩

open ColoringDiff Finset in
lemma card_identity {n : ℕ} (A C D : Finset (Fin n)) (z : ℝ) :
    (D.card:ℝ)*z = ((solo D A C).card:ℝ)*z + ((D ∩ C).card:ℝ)*z +
      ((D ∩ A).card:ℝ)*z - ((core A C D).card:ℝ)*z := by
  have h₁ := card_sdiff_add_card_inter D (A ∪ C)
  have h₂ := card_union_add_card_inter (D ∩ A) (D ∩ C)
  have ue : D ∩ (A ∪ C) = D ∩ A ∪ D ∩ C := by ext i; simp; tauto
  have ie : D ∩ A ∩ (D ∩ C) = core A C D := by ext i; simp [core]; tauto
  rw [ue] at h₁
  rw [ie] at h₂
  have h : D.card + (core A C D).card = (solo D A C).card + (D ∩ C).card + (D ∩ A).card := by
    unfold solo
    omega
  have x := congrArg (fun t : ℕ => (t:ℝ)*z) h
  push_cast at x
  linarith only [x]

end
end ColoringResidual

open Finset ColoringProjection ColoringDiff ColoringHigh in
theorem coloring_profile_projection_planes {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r j : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (small : r < z) (gj : grid z j) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    let k := ((T ∩ S).card:ℝ)*z
    let l := ((T ∩ R).card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → tests z E s t u →
    j+z ≤ s → 1-z < (1-t+j)+(1-u+j) → (1-t+j)+(1-u+j) < 1 →
    1-s+j+(1-t+j)*(1-u+j) < 1-z →
    1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) →
    4*z ≤ t-j → k ≤ j+z → (s = t → l ≤ j+z) →
    s = t ∧ t-j < 1/6 ∧ 3*(t-j)^2 < 2*z ∧ t = 2*(j+z) ∧
      k = j+z ∧ l = j+z ∧ ((core R S T).card:ℝ)*z = 0 := by
  intro s t u k l sz st tu ul test sj tl th gap edge size kc lc
  have jn := gj.nonneg zp
  have f : (1-t)*(1-u) ≤ s := by
    linarith only [gap,jn,zp,mul_nonneg (sub_nonneg.mpr (tu.trans ul.le)) jn,
      mul_nonneg (sub_nonneg.mpr ul.le) jn,sq_nonneg j]
  obtain ⟨P,Q,V,x,y,v,sm,bad⟩ :=
    coloring_profile_projection_deficit hr zp bd small sz st tu ul f test
  have pn := (show 0 ≤ ((solo R S T).card:ℝ)*z by positivity).trans x
  have qn := (show 0 ≤ ((solo S R T).card:ℝ)*z by positivity).trans y
  have vn := (show 0 ≤ ((solo T R S).card:ℝ)*z by positivity).trans v
  have gs : grid z s := ⟨_,rfl⟩
  have gt : grid z t := ⟨_,rfl⟩
  obtain ⟨eq,low,mesh,vs⟩ :=
    ColoringResidual.narrow zp gs gt st tu test gj sj tl th gap edge size pn qn vn sm.le bad
  have frame := ColoringResidual.band_of_tests zp st tu test gj sj tl th gap edge
  rw [eq,sub_self] at frame
  have en := (quad zp bd (q := 1) zero_lt_one le_rfl).1
  have pu : ((solo T R S).card:ℝ)*z ≤ u :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) zp.le
  exact ⟨eq,low,mesh,ColoringResidual.equal_pair zp en gt gj frame ⟨T.card,rfl⟩ ⟨(solo T R S).card,rfl⟩
    pu (v.trans_lt vs) (ColoringResidual.card_identity R S T z) kc (lc eq) (by positivity)⟩
