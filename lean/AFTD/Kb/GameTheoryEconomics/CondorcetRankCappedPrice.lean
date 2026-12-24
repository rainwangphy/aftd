import AFTD.Prelude

/-!
# condorcet_rank_capped_price

Topic: social_choice   Node: 9599052445c8

Provenance: helper lemma. OP-4157, IN-2651. Studying simultaneous rank replies to four candidates. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/capped_schedule.md.

Let b be Boolean. Put C=x, L=7(.61)^6, r=6(.61)/7 if true and C=1, L=6(.595)^5, r=5(.595)/6 otherwise. For real 0≤u≤g≤.494, .4577≤a≤.75(.611)+u/(4(.611)^3), 0≤l≤1, x≥.499 and s=a+l(g−u)≤x, let P be the minimum of the six affine functions with slopes 1,.6,.55,.5,.45,.4 and intercepts 0,.0612,.0777,.0963,.1176,.1423. Then 1−x+x³−C(P(g+(x³−L(s−r))/C)−P(g)+s−x)−L l(P(g)−P(u)−s+a) is at least .501.
-/

namespace RankSlab
noncomputable section
set_option maxHeartbeats 2000000
def P (x : ℝ) := min x (min (60/100*x+612/10000)
  (min (55/100*x+777/10000) (min (50/100*x+963/10000)
  (min (45/100*x+1176/10000) (40/100*x+1423/10000)))))
def top (u : ℝ) := 3/4*(611/1000) + u/(4*(611/1000)^3)

lemma chord {y z t : ℝ} (ht : 0 ≤ t) (ho : t ≤ 1) :
    (1-t)*P y+t*P z ≤ P ((1-t)*y+t*z) := by
  have aux (l m : ℝ) (a : P y ≤ l*y+m) (b : P z ≤ l*z+m) :
      (1-t)*P y+t*P z ≤ l*((1-t)*y+t*z)+m := by
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ho),
      mul_le_mul_of_nonneg_left b ht]
  unfold P
  apply le_min
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ho))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
  repeat' apply le_min
  all_goals apply aux <;> simp [P,min_le_iff]

lemma split {a b x : ℝ} (h : a ≤ x) (k : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x=(1-t)*a+t*b := by
  rcases (h.trans k).eq_or_lt with e|d
  · exact ⟨0,by norm_num,by norm_num,by rw [e] at h; linarith⟩
  have p := sub_pos.mpr d
  refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr h) p.le,
    (div_le_one p).mpr (by linarith),?_⟩
  field_simp
  ring

def affine (A B C D E F g u a : ℝ) :=
  A + B*g + C*P g + D*a + E*u + F*P u

def ends (A B C D E F g : ℝ) :=
  0 ≤ affine A B C D E F g 0 (4577/10000) ∧
  0 ≤ affine A B C D E F g 0 (top 0) ∧
  0 ≤ affine A B C D E F g g (4577/10000) ∧
  0 ≤ affine A B C D E F g g (top g)

lemma combine {A B C D E F a u g i j : ℝ}
    (cp : 0 ≤ C) (fp : 0 ≤ F) (lo : i ≤ g) (hi : g ≤ j)
    (u0 : 0 ≤ u) (ug : u ≤ g) (a0 : 4577/10000 ≤ a) (a1 : a ≤ top u)
    (left : ends A B C D E F i) (right : ends A B C D E F j) :
    0 ≤ affine A B C D E F g u a := by
  obtain ⟨t,tp,tu,ge⟩ := split lo hi
  have ch := chord (y:=i) (z:=j) tp tu
  rw [← ge] at ch
  have cg := mul_le_mul_of_nonneg_left ch cp
  have fg := mul_le_mul_of_nonneg_left ch fp
  have atg : ends A B C D E F g := by
    obtain ⟨li,lj,lk,ll⟩ := left
    obtain ⟨ri,rj,rk,rl⟩ := right
    simp only [ends,affine,top] at li lj lk ll ri rj rk rl ⊢
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [cg,congrArg (fun z => B*z) ge,mul_nonneg (sub_nonneg.mpr tu) li,mul_nonneg tp ri]
    · linarith only [cg,congrArg (fun z => B*z) ge,mul_nonneg (sub_nonneg.mpr tu) lj,mul_nonneg tp rj]
    · linarith only [cg,fg,congrArg (fun z => (B+E)*z) ge,
        mul_nonneg (sub_nonneg.mpr tu) lk,mul_nonneg tp rk]
    · linear_combination cg + fg + mul_nonneg (sub_nonneg.mpr tu) ll + mul_nonneg tp rl - (B+E+D/(4*(611/1000)^3))*ge
  obtain ⟨gi,gj,gk,gl⟩ := atg
  obtain ⟨v,vp,vo,ue⟩ := split u0 ug
  have ueq : u=v*g := by linarith
  have uh := chord (y:=0) (z:=g) vp vo
  rw [← ue] at uh
  have fu := mul_le_mul_of_nonneg_left uh fp
  simp only [affine,top] at gi gj gk gl
  have p : 0 ≤ affine A B C D E F g u (4577/10000) := by
    unfold affine
    linarith only [fu,congrArg (fun z => E*z) ueq,mul_nonneg (sub_nonneg.mpr vo) gi,mul_nonneg vp gk]
  have q : 0 ≤ affine A B C D E F g u (top u) := by
    unfold affine top
    linear_combination fu + mul_nonneg (sub_nonneg.mpr vo) gj + mul_nonneg vp gl - (E+D/(4*(611/1000)^3))*ue
  unfold affine at p q ⊢
  rcases le_total 0 D with h|h
  · linarith only [p,mul_le_mul_of_nonneg_left a0 h]
  · linarith only [q,mul_le_mul_of_nonpos_left a1 h]

structure Line where
  q : ℝ
  c : ℝ
  v : ℝ
  m : ℝ

def slope (b : Bool) : ℝ := if b then 7*(61/100)^6 else 6*(595/1000)^5
def root (b : Bool) : ℝ := if b then 6/7*(61/100) else 5/6*(595/1000)
def cap (b : Bool) (x : ℝ) := if b then x else 1
def K (b : Bool) (w : Line) :=
  1-2*(1-w.q)*w.v^3-w.q*slope b*root b-501/1000
def T (w : Line) := 1+w.m-3*(1-w.q)*w.v^2
def R (b : Bool) (w : Line) := w.q*slope b+w.m
def D (b : Bool) (w : Line) (x : ℝ) := R b w - if b then x else T w
def A (b : Bool) (w : Line) (x : ℝ) :=
  K b w-cap b x*w.c + if b then x*(x-T w) else 0
def B (b : Bool) (w : Line) (x l : ℝ) :=
  -cap b x*w.q + D b w x*l+slope b*l^2
def E (b : Bool) (w : Line) (x l : ℝ) :=
  -(D b w x*l+slope b*l^2)

def Pay (b : Bool) (w : Line) (x l g u a : ℝ) :=
  affine (A b w x) (B b w x l) (cap b x-slope b*l) (D b w x)
    (E b w x l) (slope b*l) g u a

def coeff0 (b : Bool) (w : Line) (g a : ℝ) :=
  K b w + R b w*a - if b then (a+T w+w.q*g+w.c-P g)^2/4 else T w*a+w.q*g+w.c-P g
def coeff1 (b : Bool) (w : Line) (g u : ℝ) :=
  R b w*(g-u) - slope b*(P g-P u) - if b then
    (g-u)*(T w+w.q*g+w.c-P g)/2 else T w*(g-u)
def coeff2 (b : Bool) (g u : ℝ) :=
  slope b*(g-u) - if b then (g-u)^2/4 else 0
def lin (b : Bool) (w : Line) (g u a : ℝ) :=
  coeff1 b w g u - if b then (g-u)*a/2 else 0
def Corner (b : Bool) (w : Line) (g u a : ℝ) : Prop :=
  0 ≤ coeff0 b w g a ∧ 0 ≤ coeff2 b g u ∧
  (lin b w g u a)^2 ≤ 4 * coeff0 b w g a * coeff2 b g u

lemma quadratic {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (e : q^2 ≤ 4*p*r) (l : ℝ) : 0 ≤ p+q*l+r*l^2 := by
  rcases hr.eq_or_lt with h|h
  · rw [← h] at e ⊢
    have v : q=0 := by nlinarith only [e,sq_nonneg q]
    simpa [v] using hp
  apply nonneg_of_mul_nonneg_left _ h
  linarith only [e,sq_nonneg (q+2*r*l)]

lemma corner {b : Bool} {w : Line} {g u a : ℝ} (x l : ℝ) (ok : Corner b w g u a) :
    0 ≤ Pay b w x l g u a := by
  have h := quadratic ok.1 ok.2.1 ok.2.2 l
  cases b
  · simp only [Pay,affine,A,B,D,E,cap,coeff0,lin,coeff1,coeff2,Bool.false_eq_true,if_false] at h ⊢
    linarith only [h]
  · simp only [Pay,affine,A,B,D,E,cap,coeff0,lin,coeff1,coeff2,if_true] at h ⊢
    linarith only [h,sq_nonneg (2*x-(a+l*(g-u)+T w+w.q*g+w.c-P g))]

def End (b : Bool) (w : Line) (g : ℝ) :=
  Corner b w g 0 (4577/10000) ∧ Corner b w g 0 (top 0) ∧
  Corner b w g g (4577/10000) ∧ Corner b w g g (top g)

lemma atEnd {b : Bool} {w : Line} {g : ℝ} (h : End b w g) (x l : ℝ) :
    ends (A b w x) (B b w x l) (cap b x-slope b*l) (D b w x)
      (E b w x l) (slope b*l) g :=
  ⟨corner x l h.1,corner x l h.2.1,corner x l h.2.2.1,corner x l h.2.2.2⟩

end
end RankSlab

namespace RankSlab
noncomputable section
set_option maxHeartbeats 1800000

lemma cube (x v : ℝ) (p : 0 ≤ x) (vp : 0 ≤ v) :
    3*v^2*x-2*v^3 ≤ x^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-v)) (show 0 ≤ x+2*v by linarith)]

def Price (b : Bool) (x l g u a : ℝ) :=
  let s := a+l*(g-u)
  1-x+x^3-cap b x*(P (g+(x^3-slope b*(s-root b))/cap b x)-P g+s-x)
    -slope b*l*(P g-P u-s+a)

lemma quote {b : Bool} {x l g u a : ℝ} {w : Line}
    (xp : 499/1000 ≤ x) (sx : a+l*(g-u) ≤ x)
    (h : 0 ≤ Pay b w x l g u a) (up : ∀ y, P y ≤ w.q*y+w.c)
    (good : w.q ≤ 1 ∧ 0 ≤ w.v ∧ 0 ≤ w.m) : 501/1000 ≤ Price b x l g u a := by
  let s := a+l*(g-u)
  have cp : 0 < cap b x := by cases b <;> simp [cap] <;> linarith
  let y := g+(x^3-slope b*(s-root b))/cap b x
  have q := mul_le_mul_of_nonneg_left (up y) cp.le
  have v : cap b x * (w.q*y+w.c) =
      cap b x*(w.q*g+w.c)+w.q*(x^3-slope b*(s-root b)) := by
    unfold y
    field_simp
    ring
  rw [v] at q
  have p := mul_le_mul_of_nonneg_left (cube x w.v (by linarith) good.2.1)
    (sub_nonneg.mpr good.1)
  have e := mul_nonneg good.2.2 (sub_nonneg.mpr sx)
  have r := mul_nonneg (mul_nonneg (sub_nonneg.mpr good.1)
    (sq_nonneg w.v)) (sub_nonneg.mpr sx)
  change 501/1000 ≤ 1-x+x^3-cap b x*(P y-P g+s-x)-slope b*l*(P g-P u-s+a)
  unfold s at q ⊢
  cases b <;> simp only [Pay,affine,A,B,D,E,K,R,T,cap,Bool.false_eq_true,if_false,if_true] at h q ⊢ <;>
    linarith only [h,q,p,e,r]

def Safe (b : Bool) (i j : ℝ) :=
  ∀ (x l g u a : ℝ), i ≤ g → g ≤ j → 0 ≤ u → u ≤ g →
    4577/10000 ≤ a → a ≤ top u → 0 ≤ l → l ≤ 1 →
    499/1000 ≤ x → a+l*(g-u) ≤ x → 501/1000 ≤ Price b x l g u a

lemma block {b : Bool} {i j : ℝ} (w : Line)
    (le : End b w i) (ri : End b w j) (up : ∀ y, P y ≤ w.q*y+w.c)
    (good : w.q ≤ 1 ∧ 0 ≤ w.v ∧ 0 ≤ w.m) : Safe b i j := by
  intro x l g u a ig gj u0 ug a0 a1 lp lt xp sx
  have cp : 0 ≤ cap b x - slope b*l := by
    cases b <;> norm_num [cap,slope] <;> linarith only [xp,lt]
  have fp := mul_nonneg (show 0 ≤ slope b by cases b <;> norm_num [slope]) lp
  exact quote xp sx (show 0 ≤ Pay b w x l g u a from
    combine cp fp ig gj u0 ug a0 a1 (atEnd le x l) (atEnd ri x l)) up good

lemma union {b : Bool} {i j k : ℝ} (l : Safe b i j) (r : Safe b j k) : Safe b i k := by
  intro x v g u a ig gk
  rcases le_total g j with h|h
  · exact l x v g u a ig h
  · exact r x v g u a h gk

lemma blend {q c : ℝ} (h : 45/100 ≤ q ∧ q ≤ 50/100)
    (e : c=1176/10000-426/1000*(q-45/100)) (y : ℝ) : P y ≤ q*y+c := by
  have h1 : P y ≤ 45/100*y+1176/10000 := by
    unfold P
    simp [min_le_iff]
  have h2 : P y ≤ 50/100*y+963/10000 := by
    unfold P
    simp [min_le_iff]
  linarith only [e,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h.1)]

end
end RankSlab

namespace RankSlab
noncomputable section
set_option maxHeartbeats 4300000

lemma cell0part0 : Safe false (0) (31/250) := by
  apply block ⟨3/5, 153/2500, 221/400, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell0part1 : Safe false (31/250) (93/500) := by
  apply block ⟨11/20, 777/10000, 5/8, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell0part2 : Safe false (93/500) (27/125) := by
  apply block ⟨1/2, 963/10000, 257/400, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell0part3 : Safe false (27/125) (28/125) := by
  apply block ⟨49/100, 1257/12500, 257/400, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · apply blend <;> norm_num
  · norm_num

lemma cell0part4 : Safe false (28/125) (57/250) := by
  apply block ⟨12/25, 5241/50000, 16/25, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · apply blend <;> norm_num
  · norm_num

lemma cell0part5 : Safe false (57/250) (231/1000) := by
  apply block ⟨93/200, 11121/100000, 127/200, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · apply blend <;> norm_num
  · norm_num

lemma cell0part6 : Safe false (231/1000) (247/1000) := by
  apply block ⟨23/50, 5667/50000, 127/200, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · apply blend <;> norm_num
  · norm_num

lemma cell0part7 : Safe false (247/1000) (37/100) := by
  apply block ⟨9/20, 147/1250, 51/80, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell0part8 : Safe false (37/100) (247/500) := by
  apply block ⟨2/5, 1423/10000, 16/25, 0⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma price0 : Safe false 0 (247/500) :=
  union cell0part0 ( union cell0part1 ( union cell0part2 ( union cell0part3 ( union cell0part4 ( union cell0part5 ( union cell0part6 ( union cell0part7 (cell0part8))))))))

lemma cell1part0 : Safe true (0) (31/250) := by
  apply block ⟨9/20, 147/1250, 237/400, 3/25⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part1 : Safe true (31/250) (31/200) := by
  apply block ⟨9/20, 147/1250, 121/200, 3/20⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part2 : Safe true (31/200) (93/500) := by
  apply block ⟨2/5, 1423/10000, 127/200, 8/25⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part3 : Safe true (93/500) (27/125) := by
  apply block ⟨2/5, 1423/10000, 129/200, 9/25⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part4 : Safe true (27/125) (247/1000) := by
  apply block ⟨2/5, 1423/10000, 261/400, 39/100⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part5 : Safe true (247/1000) (77/250) := by
  apply block ⟨2/5, 1423/10000, 33/50, 21/50⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part6 : Safe true (77/250) (37/100) := by
  apply block ⟨2/5, 1423/10000, 267/400, 47/100⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma cell1part7 : Safe true (37/100) (247/500) := by
  apply block ⟨2/5, 1423/10000, 7/10, 1/2⟩
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · norm_num [End, Corner, coeff0, coeff1, coeff2, lin, K, R, T, slope, root, top, P, min_def]
  · intro y
    unfold P
    norm_num [min_le_iff]
  · norm_num

lemma price1 : Safe true 0 (247/500) :=
  union cell1part0 ( union cell1part1 ( union cell1part2 ( union cell1part3 ( union cell1part4 ( union cell1part5 ( union cell1part6 (cell1part7)))))))

end
end RankSlab

theorem condorcet_rank_capped_price (b : Bool) (x l g u a : ℝ)
    (ug : u ≤ g) (gh : g ≤ 247/500) (u0 : 0 ≤ u)
    (a0 : 4577/10000 ≤ a) (a1 : a ≤ RankSlab.top u)
    (lp : 0 ≤ l) (lt : l ≤ 1) (xp : 499/1000 ≤ x) (sx : a+l*(g-u) ≤ x) :
    501/1000 ≤ RankSlab.Price b x l g u a := by
  have h : RankSlab.Safe b 0 (247/500) := by
    cases b
    · exact RankSlab.price0
    · exact RankSlab.price1
  exact h x l g u a (u0.trans ug) gh u0 ug a0 a1 lp lt xp sx
