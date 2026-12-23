import AFTD.Prelude

/-!
# condorcet_rank_clipped_profile

Topic: social_choice   Node: 244ecd74c895

Provenance: helper lemma. OP-4157, IN-2610. Testing the rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/direct_profiles.md.

On an n-bin grid of mesh h at most 1/10000 with a grid point at .694, take k between one and three. Form the profile t^k times the product of the last 4-k of three sequences A, B, C, at t=i h. Each sequence is initially nonnegative, increases by at least (4-k)h/4 per bin and reaches .694 by the given grid point. Below it bound its increment times t^k by h times w(k,t+h), where w is the maximum of (4-s)/4 times (t+h)^(k-s) over s between one and k. The sum of the profile increments clipped above at h is at least .502.
-/

open Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 3200
noncomputable section
namespace SharedEnvelope
def cut : ℝ := 694 / 1000
def start : ℝ := 524 / 1000
def err (t : ℝ) := 246/100 * max 0 (t-start)
def slope (k : ℕ) : ℝ := if k=1 then 3/4 else if k=2 then 1/2 else 1/4
def line (k : ℕ) (t : ℝ) := slope k*t+(1-slope k)*cut
def w (k : ℕ) (t : ℝ) : ℝ :=
  if k=1 then 3/4 else if k=2 then max (1/2) (3/4*t) else
    max (1/4) (max (1/2*t) (3/4*t^2))
def f (k : ℕ) (t a b c : ℝ) : ℝ :=
  if k=1 then t*a*b*c else if k=2 then t*t*b*c else t*t*t*c

def cost (k : ℕ) (v : ℝ) : ℝ :=
  let L := line k v
  if k=1 then L^3+3*w k v*L^2 else if k=2 then 2*v*L^2+2*w k v*L
  else 3*v^2*L+w k v

lemma den (k : ℕ) : 0 ≤ slope k ∧ slope k ≤ 1 ∧ 1/4 ≤ slope k := by
  unfold slope
  split_ifs <;> norm_num

lemma line_good (k : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ line k x := by
  have a := den k
  exact add_nonneg (mul_nonneg a.1 hx) (mul_nonneg (sub_nonneg.mpr a.2.1)
    (by norm_num [cut]))

lemma chord1 (v : ℝ) (a : 0 ≤ v) (b : v ≤ cut) :
    (3/4*v+1/4*cut)^3+3*(3/4)*(3/4*v+1/4*cut)^2 ≤ 1+err v := by
  by_cases l : v ≤ start
  · rw [err,max_eq_left (by linarith : v-start ≤ 0)]
    have H : 3/4*v+1/4*cut ≤ 3/4*start+1/4*cut := by linarith
    have h : 0 ≤ 3/4*v+1/4*cut := by unfold cut; positivity
    have u := pow_le_pow_left₀ h H 3
    have w := pow_le_pow_left₀ h H 2
    unfold cut start at *
    linarith only [u,w]
  rw [err,max_eq_right (by linarith : 0 ≤ v-start)]
  have u : 0 ≤ (v-start)*(cut-v) := mul_nonneg (by linarith) (by linarith)
  unfold cut start at *
  linarith only [a,b,l,u,mul_nonneg u a]

lemma chord2 (v : ℝ) (a : 0 ≤ v) (b : v ≤ cut) :
    2*v*(1/2*v+1/2*cut)^2+2*max (1/2) (3/4*v)*(1/2*v+1/2*cut) ≤ 1+err v := by
  have x : 0 ≤ 1/2*v+1/2*cut := by unfold cut; positivity
  by_cases l : v ≤ start
  · rw [err,max_eq_left (by linarith : v-start ≤ 0),
      max_eq_left (by unfold start at l; linarith : 3/4*v ≤ 1/2)]
    have H : 1/2*v+1/2*cut ≤ 1/2*start+1/2*cut := by linarith
    have u := mul_le_mul l (pow_le_pow_left₀ x H 2) (sq_nonneg _) (by norm_num [start])
    unfold cut start at *
    linarith only [H,u]
  rw [err,max_eq_right (by linarith : 0 ≤ v-start)]
  have u : 0 ≤ (v-start)*(cut-v) := mul_nonneg (by linarith) (by linarith)
  have d : 0 ≤ v-start := by linarith
  rcases le_total (3/4*v) (1/2) with h|h
  · rw [max_eq_left h]
    unfold cut start at *
    linarith only [d,b,u,mul_nonneg u a]
  rw [max_eq_right h]
  unfold cut start at *
  linarith only [d,b,u,mul_nonneg u a]

lemma chord3 (v : ℝ) (a : 0 ≤ v) (b : v ≤ cut) :
    3*v^2*(1/4*v+3/4*cut)+max (1/4) (max (1/2*v) (3/4*v^2)) ≤ 1+err v := by
  have h1 : v^2 ≤ cut^2 := pow_le_pow_left₀ a b 2
  have e : max (1/4) (max (1/2*v) (3/4*v^2)) ≤ 37/100 := by
    unfold cut at *
    refine max_le (by norm_num) (max_le ?_ ?_) <;> linarith
  by_cases l : v ≤ start
  · rw [err,max_eq_left (by linarith : v-start ≤ 0)]
    have H : 1/4*v+3/4*cut ≤ 1/4*start+3/4*cut := by linarith
    have u := mul_le_mul (pow_le_pow_left₀ a l 2) H (by unfold cut; positivity) (sq_nonneg _)
    unfold cut start at *
    linarith only [u,e]
  rw [err,max_eq_right (by linarith : 0 ≤ v-start)]
  have u : 0 ≤ (v-start)*(cut-v) := mul_nonneg (by linarith) (by linarith)
  have d : 0 ≤ v-start := by linarith
  unfold cut start at *
  linarith only [d,b,u,mul_nonneg u a,e]

lemma chord (k : ℕ) (v : ℝ) (a : 0 ≤ v) (b : v ≤ cut) :
    cost k v ≤ 1+err v := by
  by_cases h : k=1
  · simpa [cost,line,w,slope,h,show (1:ℝ)-3/4=1/4 by norm_num] using chord1 v a b
  by_cases i : k=2
  · simpa [cost,line,w,slope,h,i,show (1:ℝ)-(2:ℝ)⁻¹=1/2 by norm_num] using chord2 v a b
  simpa [cost,line,w,slope,h,i,show (1:ℝ)-(4:ℝ)⁻¹=3/4 by norm_num] using chord3 v a b

structure Segment (x y u v : ℝ) : Prop where
  lo : 0 ≤ u
  le : u ≤ x
  inc : u ≤ v
  gain : v-u ≤ y-x

lemma Segment.mono {x y u v : ℝ} (p : Segment x y u v) : x ≤ y :=
  by linarith only [p.gain,p.inc]
lemma Segment.top {x y u v : ℝ} (p : Segment x y u v) : v ≤ y :=
  by linarith only [p.le,p.gain]
lemma Segment.prod {x y u v a b c d : ℝ} (p : Segment x y u v) (q : Segment a b c d) :
    Segment (x*a) (y*b) (u*c) (v*d) := by
  have e := p.lo.trans p.le
  have l := q.lo.trans q.inc
  refine ⟨mul_nonneg p.lo q.lo,mul_le_mul p.le q.le q.lo e,
    mul_le_mul p.inc q.inc q.lo (p.lo.trans p.inc),?_⟩
  have h1 := mul_le_mul p.gain q.top l (sub_nonneg.mpr p.mono)
  have h2 := mul_le_mul p.le q.gain (sub_nonneg.mpr q.inc) e
  linarith only [h1,h2]

lemma Segment.pack {t v a b c A B C x y z X Y Z : ℝ} (k : ℕ)
    (p : Segment a A x X) (q : Segment b B y Y) (r : Segment c C z Z)
    (t0 : 0 ≤ t) (tv : t ≤ v) :
    f k v X Y Z-f k t x y z ≤ f k v A B C-f k t a b c := by
  have s : Segment t v t v := ⟨t0,le_rfl,tv,le_rfl⟩
  unfold f
  split_ifs
  · exact (((s.prod p).prod q).prod r).gain
  · exact (((s.prod s).prod q).prod r).gain
  · exact (((s.prod s).prod s).prod r).gain

lemma clipped (a b t h : ℝ) (k : ℕ) (lo : 0 ≤ a) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (up : slope k*h ≤ b-a) :
    Segment a b (min a (line k t)) (min b (line k (t+h))) := by
  have e := mul_nonneg (den k).1 hh
  have v : line k (t+h) = line k t + slope k*h := by unfold line; ring
  rw [v]
  refine ⟨le_min lo (line_good _ _ ht),min_le_left _ _,
    min_le_min (by linarith) (by linarith),?_⟩
  rcases le_total a (line k t) with l|l
  · rw [min_eq_left l]
    linarith only [min_le_left b (line k t+slope k*h)]
  rw [min_eq_right l]
  linarith only [up,min_le_right b (line k t+slope k*h)]

lemma xyz {u v w a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (u1 : u ≤ a) (v1 : v ≤ b) (w1 : w ≤ c) : u*v*w ≤ a*b*c :=
  mul_le_mul (mul_le_mul u1 v1 hv (hu.trans u1)) w1 hw
    (mul_nonneg (hu.trans u1) (hv.trans v1))

lemma budget {t v h x y z X Y Z : ℝ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (eq : v=t+h)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (xin : x ≤ X) (yin : y ≤ Y) (zin : z ≤ Z)
    (X1 : X ≤ line k v) (Y1 : Y ≤ line k v) (Z1 : Z ≤ line k v)
    (a : t^k*(X-x) ≤ h*w k v) (b : t^k*(Y-y) ≤ h*w k v)
    (c : t^k*(Z-z) ≤ h*w k v) :
    f k v X Y Z - f k t x y z ≤ h*cost k v := by
  have x1 := x0.trans xin
  have y1 := y0.trans yin
  have z1 := z0.trans zin
  have tv : t ≤ v := by linarith
  have v0 := ht.trans tv
  have hx := xin.trans X1
  have hy := yin.trans Y1
  have dx := mul_nonneg (pow_nonneg ht k) (sub_nonneg.mpr xin)
  have dy := mul_nonneg (pow_nonneg ht k) (sub_nonneg.mpr yin)
  have dz := mul_nonneg (pow_nonneg ht k) (sub_nonneg.mpr zin)
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · simp only [f,cost,↓reduceIte]
    have p := mul_le_mul_of_nonneg_left (xyz x1 y1 z1 X1 Y1 Z1) hh
    have q := xyz dx y1 z1 a Y1 Z1
    have r := xyz dy x0 z1 b hx Z1
    have s := xyz dz x0 y0 c hx hy
    rw [eq] at *
    linarith only [p,q,r,s]
  · simp [f,cost]
    have p := mul_le_mul_of_nonneg_left (xyz v0 y1 z1 le_rfl Y1 Z1) hh
    have q := mul_le_mul_of_nonneg_left (xyz ht y1 z1 tv Y1 Z1) hh
    have r := mul_le_mul b Z1 z1 (dy.trans b)
    have s := mul_le_mul c hy y0 (dz.trans c)
    rw [eq] at *
    linarith only [p,q,r,s]
  simp [f,cost]
  have p := mul_le_mul_of_nonneg_left (xyz v0 v0 z1 le_rfl le_rfl Z1) hh
  have q := mul_le_mul_of_nonneg_left (xyz ht v0 z1 tv le_rfl Z1) hh
  have r := mul_le_mul_of_nonneg_left (xyz ht ht z1 tv tv Z1) hh
  rw [eq] at *
  linarith only [p,q,r,c]

lemma high {t h a b c A B C : ℝ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3)
    (ht : cut ≤ t) (hh : 0 ≤ h)
    (ha : cut ≤ a) (hb : cut ≤ b) (hc : cut ≤ c)
    (pa : slope k*h ≤ A-a) (pb : slope k*h ≤ B-b) (pc : slope k*h ≤ C-c) :
    h ≤ f k (t+h) A B C - f k t a b c := by
  have ce : 0 ≤ cut := by norm_num [cut]
  have q := mul_nonneg (den k).1 hh
  have s : Segment t (t+h) cut (cut+h) := ⟨ce,ht,by linarith,by linarith⟩
  have u : Segment a A cut (cut+slope k*h) := ⟨ce,ha,by linarith,by linarith⟩
  have w : Segment b B cut (cut+slope k*h) := ⟨ce,hb,by linarith,by linarith⟩
  have e : Segment c C cut (cut+slope k*h) := ⟨ce,hc,by linarith,by linarith⟩
  have l := pow_nonneg hh 3
  have m := pow_nonneg hh 4
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · refine le_trans ?_ (((s.prod u).prod w).prod e).gain
    norm_num [slope,cut]
    linarith only [hh,sq_nonneg h,l,m]
  · norm_num [f]
    refine le_trans ?_ (((s.prod s).prod w).prod e).gain
    norm_num [slope,cut]
    linarith only [hh,sq_nonneg h,l,m]
  norm_num [f]
  refine le_trans ?_ (((s.prod s).prod s).prod e).gain
  norm_num [slope,cut]
  linarith only [hh,sq_nonneg h,l,m]

def debt (h t : ℝ) := 123/100*(max 0 (t-start))^2 + 246/100*h*max 0 (t-start)
lemma payment (t h : ℝ) (hh : 0 ≤ h) :
    h*err (t+h) ≤ debt h (t+h) - debt h t := by
  unfold debt err
  rcases le_total start t with e|e
  · rw [max_eq_right (by linarith : 0 ≤ t+h-start),max_eq_right (by linarith : 0 ≤ t-start)]
    linarith only [sq_nonneg h]
  rw [max_eq_left (by linarith : t-start ≤ 0)]
  linarith only [sq_nonneg (max 0 (t+h-start))]

def cell (h : ℝ) (i : ℕ) : ℝ := i*h
lemma cs (h : ℝ) (i : ℕ) : cell h (i+1)=cell h i+h := by simp [cell,add_mul]
structure Path (k n mid : ℕ) (h : ℝ) (A : ℕ → ℝ) : Prop where
  pos : 0 ≤ A 0
  rate : ∀ i<n, slope k*h ≤ A (i+1)-A i
  cross : cut ≤ A mid
  price : ∀ i < mid, (cell h i)^k*(A (i+1)-A i) ≤ h*w k (cell h (i+1))

variable {k n mid : ℕ} {h : ℝ} {A B C : ℕ → ℝ}
lemma Path.rise (p : Path k n mid h A) (hh : 0 ≤ h) {i j : ℕ} (a : i ≤ j) (b : j ≤ n) :
    A i ≤ A j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (by linarith only [p.rate j (by omega),mul_nonneg (den k).1 hh])

def trim (k : ℕ) (h : ℝ) (A : ℕ → ℝ) (i : ℕ) := min (A i) (line k (cell h i))
lemma Path.seg (p : Path k n mid h A) (hh : 0 ≤ h) {i : ℕ} (a : i<n) :
    Segment (A i) (A (i+1)) (trim k h A i) (trim k h A (i+1)) := by
  unfold trim
  rw [cs]
  exact clipped _ _ _ _ _ (p.pos.trans (p.rise hh (Nat.zero_le i) a.le))
    (by unfold cell; positivity) hh (p.rate i a)

lemma Path.pay (p : Path k n mid h A) (hh : 0 ≤ h) (mn : mid ≤ n) {i : ℕ} (a : i < mid) :
    cell h i ^ k * (trim k h A (i+1) - trim k h A i) ≤ h * w k (cell h (i+1)) :=
  (mul_le_mul_of_nonneg_left (p.seg hh (a.trans_le mn)).gain
    (pow_nonneg (by unfold cell; positivity) _)).trans (p.price i a)

def joint (k : ℕ) (h : ℝ) (A B C : ℕ → ℝ) (i : ℕ) := f k (cell h i) (A i) (B i) (C i)
def mass (k : ℕ) (h : ℝ) (A B C : ℕ → ℝ) (i : ℕ) := joint k h A B C (i+1)-joint k h A B C i
def paid (k : ℕ) (h : ℝ) (A B C : ℕ → ℝ) (i : ℕ) := min (mass k h A B C i) h

lemma payLow (hk : 1 ≤ k ∧ k ≤ 3) (mn : mid ≤ n)
    (hh : 0 ≤ h) (cm : cell h mid = cut)
    (a : Path k n mid h A) (b : Path k n mid h B) (c : Path k n mid h C)
    (i : ℕ) (hi : i < mid) :
    mass k h (trim k h A) (trim k h B) (trim k h C) i ≤
      paid k h A B C i + (debt h (cell h (i+1))-debt h (cell h i)) := by
  have ap := a.seg hh (hi.trans_le mn)
  have bp := b.seg hh (hi.trans_le mn)
  have cp := c.seg hh (hi.trans_le mn)
  have ix : 0 ≤ cell h i := by unfold cell; positivity
  have iy : 0 ≤ cell h (i+1) := by unfold cell; positivity
  have jx : cell h (i+1) ≤ cut := by
    rw [← cm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh
  have l := Segment.pack (v:=cell h (i+1)) k ap bp cp ix (by rw [cs]; linarith)
  have u := budget k hk ix hh (cs h i) ap.lo bp.lo cp.lo ap.inc bp.inc cp.inc
    (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
    (a.pay hh mn hi) (b.pay hh mn hi) (c.pay hh mn hi)
  have e := mul_le_mul_of_nonneg_left (chord k _ iy jx) hh
  have dh := payment (cell h i) h hh
  rw [← cs] at dh
  have he : 0 ≤ h*err (cell h (i+1)) := mul_nonneg hh (mul_nonneg (by norm_num) (le_max_left _ _))
  unfold paid mass joint
  rcases le_total (f k (cell h (i+1)) (A (i+1)) (B (i+1)) (C (i+1)) - f k (cell h i) (A i) (B i) (C i)) h with lt|lt
  · rw [min_eq_left lt]
    linarith only [l,he,dh]
  rw [min_eq_right lt]
  linarith only [u,e,dh]

lemma Path.midEq (p : Path k n mid h A) (cm : cell h mid = cut) :
    trim k h A mid = cut := by
  rw [trim,cm,show line k cut=cut by unfold line; ring,min_eq_right p.cross]

lemma lowTotal (hk : 1 ≤ k ∧ k ≤ 3) (mn : mid ≤ n)
    (hh : 0 ≤ h) (cm : cell h mid = cut)
    (a : Path k n mid h A) (b : Path k n mid h B) (c : Path k n mid h C) :
    cut^4-debt h cut ≤ ∑ i ∈ range mid, paid k h A B C i := by
  have h1 := sum_le_sum (s:=range mid) (fun i hi => payLow hk mn hh cm a b c i (mem_range.mp hi))
  unfold mass at h1
  rw [sum_range_sub,sum_add_distrib,sum_range_sub (fun i => debt h (cell h i))] at h1
  have fm : joint k h (trim k h A) (trim k h B) (trim k h C) mid = cut^4 := by
    rw [joint,a.midEq cm,b.midEq cm,c.midEq cm,cm]
    unfold f
    split_ifs <;> ring
  have fz : joint k h (trim k h A) (trim k h B) (trim k h C) 0 = 0 := by
    unfold joint f
    split_ifs <;> simp [cell]
  rw [fm,fz,cm,show debt h (cell h 0)=0 by norm_num [cell,debt,start]] at h1
  linarith only [h1]

lemma highTotal (hk : 1 ≤ k ∧ k ≤ 3) (mn : mid ≤ n)
    (hh : 0 ≤ h) (cm : cell h mid = cut) (cn : cell h n=1)
    (a : Path k n mid h A) (b : Path k n mid h B) (c : Path k n mid h C) :
    1-cut ≤ ∑ i ∈ Ico mid n, paid k h A B C i := by
  have step (i : ℕ) (hi : i ∈ Ico mid n) : paid k h A B C i = h := by
    obtain ⟨im,il⟩ := mem_Ico.mp hi
    have p : cut ≤ cell h i := by
      rw [← cm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr im) hh
    unfold paid mass joint
    rw [cs]
    exact min_eq_right (high k hk p hh (a.cross.trans (a.rise hh im il.le))
      (b.cross.trans (b.rise hh im il.le)) (c.cross.trans (c.rise hh im il.le))
      (a.rate i il) (b.rate i il) (c.rate i il))
  rw [sum_congr rfl step,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub mn,sub_mul]
  exact le_of_eq (by rw [← cn,← cm]; rfl)

end SharedEnvelope
end
open SharedEnvelope

theorem condorcet_rank_clipped_profile (k n mid : ℕ) (h : ℝ)
    (hk : 1 ≤ k ∧ k ≤ 3) (mn : mid ≤ n)
    (hh : 0 ≤ h) (small : h ≤ 1/10000) (cm : SharedEnvelope.cell h mid = SharedEnvelope.cut)
    (cn : SharedEnvelope.cell h n=1)
    (A B C : ℕ → ℝ) (a : SharedEnvelope.Path k n mid h A)
    (b : SharedEnvelope.Path k n mid h B) (c : SharedEnvelope.Path k n mid h C) :
    502/1000 ≤ ∑ i ∈ Finset.range n, SharedEnvelope.paid k h A B C i := by
  rw [← sum_range_add_sum_Ico _ mn]
  have u := add_le_add (lowTotal hk mn hh cm a b c) (highTotal hk mn hh cm cn a b c)
  refine le_trans ?_ u
  norm_num [cut,debt,start]
  linarith only [small]
