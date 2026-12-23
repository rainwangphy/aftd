import AFTD.Prelude

/-!
# condorcet_rank_nested_obstruction

Topic: social_choice   Node: 17605ddc7555

Provenance: helper lemma. OP-4157, IN-2610. The four-seat election question at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/nested_anchors.md. A nested test of the promotion approach after the ordered response failed. A conditional CDF column through i uses copies through i in the no-shift case and strictly below i in the shifted case. The independent redraw always uses its strict win rate.

For the clipped rank response with independent residual fill and redraw at target .501, start from one shared uniform anchor and three independent ranks, respond, then respond three times to four conditionally independent copies. The five prices including the final test against the anchor all exceed .501. Now share the maximum of this anchor and one fourth-stage response. Repeat with this pair and two fresh ranks, then three rounds of four copies. Those four prices also exceed .501. Yet the probability that the shared pair and two final copies all lie below the chosen cut, plus the uniform mass above or at the cut, is below one half. This holds for ten bins with copying in place and cut six.
-/

open Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
namespace NestRank
def D : ℕ := 10^60
structure Ball where
  c : ℕ
  e : ℕ
  deriving DecidableEq

def point (c : ℕ) : Ball := ⟨c,0⟩
def zero := point 0
def one := point D
def add (a b : Ball) : Ball := ⟨a.c+b.c,a.e+b.e⟩
def sub (a b : Ball) : Ball := ⟨a.c-b.c,a.e+b.e+(b.c-a.c)⟩
def supB (a b : Ball) : Ball := ⟨max a.c b.c,a.e+b.e⟩
def mul (a b : Ball) : Ball :=
  ⟨a.c*b.c/D,(a.e*(b.c+b.e)+a.c*b.e)/D+2⟩
def ratio (a b : Ball) : Ball :=
  let m := a.c*D/b.c
  ⟨m, (a.e*D+m*b.e+b.c)/(b.c-b.e)+1⟩
def sm (f : ℕ → Ball) : ℕ → Ball
  | 0 => zero
  | i+1 => add (sm f i) (f i)
def ok (a : Ball) (x : ℝ) := |(D:ℝ)*x-a.c| ≤ a.e
lemma dp : (0:ℝ) < D := by norm_num [D]
lemma ok_pt (c : ℕ) : ok (point c) ((c:ℝ)/D) := by
  have h := dp.ne'
  simp [point,ok,mul_div_cancel₀ _ h]
lemma ok_zero : ok zero 0 := by simp [ok,zero,point]
lemma ok_one : ok one 1 := by simp [ok,one,point]

variable {a b : Ball} {x y : ℝ}
lemma plus (ha : ok a x) (hb : ok b y) : ok (add a b) (x+y) := by
  simp only [ok,add,Nat.cast_add,abs_le] at *
  constructor <;> linarith
lemma minus (ha : ok a x) (hb : ok b y) : ok (sub a b) (x-y) := by
  simp only [ok,sub,Nat.cast_add,abs_le] at *
  have h : (↑(a.c-b.c) : ℝ)+b.c=↑(b.c-a.c)+a.c := by
    exact_mod_cast (show a.c-b.c+b.c=b.c-a.c+a.c by omega)
  have g : (0:ℝ) ≤ ↑(b.c-a.c) := by positivity
  constructor <;> linarith
lemma bigger (ha : ok a x) (hb : ok b y) : ok (supB a b) (max x y) := by
  simp only [ok,supB,Nat.cast_add,Nat.cast_max,abs_le] at *
  have e : (0:ℝ) ≤ a.e := by positivity
  have f : (0:ℝ) ≤ b.e := by positivity
  rw [mul_max_of_nonneg _ _ dp.le]
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [add_max]
    exact max_le (by linarith [le_max_left ((D:ℝ)*x) ((D:ℝ)*y)])
      (by linarith [le_max_right ((D:ℝ)*x) ((D:ℝ)*y)])
  · apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [le_max_left (a.c:ℝ) (b.c:ℝ)])
      (by linarith [le_max_right (a.c:ℝ) (b.c:ℝ)])

lemma rounding (m n : ℕ) (hn : 0 < n) :
    |(m:ℝ)-↑(m/n)*n| ≤ n ∧ (m:ℝ) ≤ (↑(m/n)+1)*n := by
  have l : (↑(m/n):ℝ)*n ≤ m := by exact_mod_cast Nat.div_mul_le_self m n
  have u : (m:ℝ) ≤ (↑(m/n)+1)*n := by
    exact_mod_cast (show m ≤ (m/n+1)*n by rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add hn).le)
  exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr l)]; linarith, u⟩
lemma times (ha : ok a x) (hb : ok b y) : ok (mul a b) (x*y) := by
  have t := dp
  have g : |(D:ℝ)*y| ≤ (b.c:ℝ)+b.e := by
    unfold ok at hb
    rw [abs_le] at hb ⊢
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) b.c]
  have l := mul_le_mul ha g (abs_nonneg _) (Nat.cast_nonneg _)
  have s := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) a.c)
  have h := rounding (a.c*b.c) D (by exact_mod_cast t)
  have k := (rounding (a.e*(b.c+b.e)+a.c*b.e) D (by exact_mod_cast t)).2
  simp only [Nat.cast_mul,Nat.cast_add] at h k
  simp only [ok,mul,Nat.cast_add,Nat.cast_ofNat]
  apply le_of_mul_le_mul_right _ t
  rw [← abs_of_pos t,← abs_mul, abs_of_pos t]
  rw [←abs_mul] at l
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a.c), ←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a.c)] at s
  rw [abs_le] at l s ⊢
  rcases h with ⟨h,_⟩
  rw [abs_le] at h
  constructor <;> linarith
lemma quot (ha : ok a x) (hb : ok b y) (pos : b.e < b.c) : ok (ratio a b) (x/y) := by
  have t := dp
  let m := a.c*D/b.c
  have h := (rounding (a.c*D) b.c (by omega)).1
  rw [Nat.cast_mul] at h
  have k := (rounding (a.e*D+m*b.e+b.c) (b.c-b.e) (by omega)).2
  rw [Nat.cast_sub pos.le] at k
  simp only [Nat.cast_mul,Nat.cast_add] at k
  have bb : (b.e:ℝ)<b.c := by exact_mod_cast pos
  have by' : (b.c:ℝ)-b.e ≤ (D:ℝ)*y := by unfold ok at hb; rw [abs_le] at hb; linarith
  have g := lt_of_lt_of_le (sub_pos.mpr bb) by'
  have py : 0 < y := pos_of_mul_pos_right g t.le
  have l := mul_le_mul_of_nonneg_right ha t.le
  have s := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m)
  rw [←abs_of_pos t, ←abs_mul, abs_of_pos t] at l
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m), ←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at s
  change |(a.c:ℝ)*D-↑m*b.c| ≤ b.c at h
  simp only [ok,ratio,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ g
  rw [←abs_of_pos g,←abs_mul,abs_of_pos g,sub_mul,
    show (D:ℝ)*(x/y)*(D*y)=D*x*D by field_simp]
  apply le_trans _ (mul_le_mul_of_nonneg_left by' (by positivity))
  rw [abs_le] at l s h ⊢
  constructor <;> linarith only [l,s,h,k]
lemma sumOK (f : ℕ → Ball) (g : ℕ → ℝ) (i : ℕ) (h : ∀ j < i, ok (f j) (g j)) :
    ok (sm f i) (∑ j ∈ range i, g j) := by
  induction i with
  | zero => simpa [sm] using ok_zero
  | succ i ih =>
    rw [sm,sum_range_succ]
    exact plus (ih fun j hj => h j (by omega)) (h i (by omega))
variable (n lag : ℕ)
def unitB := point (D/n)
def target := point (501*D/1000)
def u (i : ℕ) := point ((i+1)*(D/n))
def diff (F : ℕ → Ball) (i : ℕ) := if i=0 then F i else sub (F i) (F (i-1))
def mass (w : ℕ → Ball) (F : ℕ → ℕ → Ball) (i : ℕ) :=
  sm (fun x => mul (w x) (diff (F x) i)) n
def q (d : ℕ → Ball) (j : ℕ) :=
  if j+1<n+lag then ratio (unitB n) (supB (unitB n) (d j)) else zero
def cp (d : ℕ → Ball) (F : ℕ → Ball) :=
  sm (fun j => mul (diff F j) (q n lag d j))
def useB (d : ℕ → Ball) := sm (fun j => mul (d j) (q n lag d j))
def coin (d : ℕ → Ball) := sm (fun j => mul (d j) (sub one (u n j))) n
def rate (d : ℕ → Ball) :=
  ratio (sub (useB n lag d n) target) (sub (useB n lag d n) (coin n d))
def row (d : ℕ → Ball) (F : ℕ → Ball) (i : ℕ) :=
  let p := useB n lag d n
  let r := rate n lag d
  add (mul r (u n i)) (mul (sub one r) (add (cp n lag d F (i+lag))
    (ratio (mul (sub one (cp n lag d F n)) (sub (u n i) (useB n lag d (i+lag)))) (sub one p))))
def good (d : ℕ → Ball) : Prop :=
  let p := useB n lag d n
  let s := coin n d
  ((List.range n).all fun j => decide ((d j).e < D/n)) = true ∧
    target.c+p.e < p.c ∧ (sub p s).e < (sub p s).c ∧ (sub one p).e < (sub one p).c
instance (d : ℕ → Ball) : Decidable (good n lag d) := by unfold good; dsimp; infer_instance

def sq (a : Ball) := mul a a
def cube (a : Ball) := mul (sq a) a
def W (_ : ℕ) := unitB n
def A (x i : ℕ) := if x ≤ i then cube (u n i) else zero
def response (w : ℕ → Ball) (F : ℕ → ℕ → Ball) (x : ℕ) := row n lag (mass n w F) (F x)
def amplify (w : ℕ → Ball) (F : ℕ → ℕ → Ball) (x i : ℕ) := sq (sq (response n lag w F x i))
def B := amplify n lag (W n) (A n)
def C := amplify n lag (W n) (B n lag)
def G := amplify n lag (W n) (C n lag)
def R := response n lag (W n) (G n lag)
def E (x i : ℕ) := if x ≤ i then cube (R n lag x i) else zero
def root (i : ℕ) := sm (fun x => mul (W n x) (R n lag x i)) (i+1)
def V := diff (root n lag)
def H (x i : ℕ) := if x ≤ i then sq (u n i) else zero
def I := amplify n lag (V n lag) (H n)
def J := amplify n lag (V n lag) (I n lag)
def K := amplify n lag (V n lag) (J n lag)
def Y := response n lag (V n lag) (K n lag)
def fin (k : ℕ) := sm (fun x => mul (V n lag x) (sq (Y n lag x (k-1)))) k

noncomputable section
def fresh (i : ℕ) := ((i:ℝ)+1)*(1/(n:ℝ))
def delta (F : ℕ → ℝ) (i : ℕ) := if i=0 then F i else F i-F (i-1)
def gate (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :=
  let d := fun i => ∑ x ∈ range n, w x * delta (F x) i
  let q' := fun j => if j+1<n+lag then (1/(n:ℝ)) / max (1/(n:ℝ)) (d j) else 0
  let copy := fun x i => ∑ j ∈ range i, delta (F x) j * q' j
  let used := fun i => ∑ j ∈ range i, d j * q' j
  let p := used n
  let s := ∑ j ∈ range n, d j * (1-fresh n j)
  let r := if 501/1000 < p then (p-501/1000)/(p-s) else 0
  (fun x i => r*fresh n i + (1-r)*(copy x (i+lag) +
    (1-copy x n)*(fresh n i-used (i+lag))/(1-p)), p)
def within (w : ℕ → Ball) (v : ℕ → ℝ) := ∀ i < n, ok (w i) (v i)
def tracks (F : ℕ → ℕ → Ball) (T : ℕ → ℕ → ℝ) := ∀ x < n, within n (F x) (T x)
set_option maxHeartbeats 500000
lemma unit_ok (hn : 0<n) (hd : n ∣ D) : ok (unitB n) (1/(n:ℝ)) := by
  simp only [unitB,point,ok]
  rw [mul_one_div,Nat.cast_div hd (by positivity : (n:ℝ) ≠ 0)]; norm_num
lemma fresh_ok (hn : 0<n) (hd : n ∣ D) (i : ℕ) : ok (u n i) (fresh n i) := by
  have e : (↑(D/n):ℝ)=(D:ℝ)/n := Nat.cast_div hd (by positivity)
  simp only [u,point,ok,fresh]
  rw [Nat.cast_mul,e,Nat.cast_add,Nat.cast_one]
  ring_nf
  norm_num
lemma target_ok : ok target (501/1000) := by norm_num [ok,target,point,D]
lemma diff_ok {F : ℕ → Ball} {T : ℕ → ℝ} (h : within n F T) (i : ℕ) (hi : i<n) :
    ok (diff F i) (delta T i) := by
  unfold diff delta
  split
  · exact h i hi
  exact minus (h i hi) (h (i-1) (by omega))
lemma square {a : Ball} {x : ℝ} (h : ok a x) : ok (sq a) (x^2) := by
  rw [pow_two]
  exact times h h
lemma cubed {a : Ball} {x : ℝ} (h : ok a x) : ok (cube a) (x^3) := by
  rw [pow_succ]
  exact times (square h) h
lemma step (hn : 0<n) (hd : n ∣ D) (hl : lag ≤ 1)
    {w : ℕ → Ball} {v : ℕ → ℝ} {F : ℕ → ℕ → Ball} {T : ℕ → ℕ → ℝ}
    (hw : within n w v) (hf : tracks n F T) (goodD : good n lag (mass n w F)) :
    501/1000 < (gate n lag v T).2 ∧ tracks n (response n lag w F) (gate n lag v T).1 := by
  let d := mass n w F
  let f := fun i => ∑ x ∈ range n, v x * delta (T x) i
  let q' := fun j => if j+1<n+lag then (1/(n:ℝ)) / max (1/(n:ℝ)) (f j) else 0
  let copy := fun x i => ∑ j ∈ range i, delta (T x) j * q' j
  let used := fun i => ∑ j ∈ range i, f j * q' j
  let p := used n
  let s := ∑ j ∈ range n, f j * (1-fresh n j)
  let r := if 501/1000 < p then (p-501/1000)/(p-s) else 0
  have hm : within n d f := by
    intro i hi
    exact sumOK _ (fun x => v x * delta (T x) i) n fun x hx =>
      times (hw x hx) (diff_ok n (hf x hx) i hi)
  obtain ⟨g₁,g₂,g₃,g₄⟩ := goodD
  have hq : within n (q n lag d) q' := by
    intro i hi
    unfold q q'
    split
    · have he : (d i).e < D/n := of_decide_eq_true
        (List.all_eq_true.mp g₁ i (List.mem_range.mpr hi))
      exact quot (unit_ok n hn hd) (bigger (unit_ok n hn hd) (hm i hi))
        (by simp only [supB,unitB,point,zero_add]; exact he.trans_le (le_max_left _ _))
    exact ok_zero
  have hc (x) (hx : x<n) (i) (hi : i ≤ n) : ok (cp n lag d (F x) i) (copy x i) :=
    sumOK _ (fun j => delta (T x) j * q' j) i fun j hj =>
      times (diff_ok n (hf x hx) j (hj.trans_le hi)) (hq j (hj.trans_le hi))
  have hu (i) (hi : i ≤ n) : ok (useB n lag d i) (used i) :=
    sumOK _ (fun j => f j * q' j) i fun j hj =>
      times (hm j (hj.trans_le hi)) (hq j (hj.trans_le hi))
  have hs : ok (coin n d) s := sumOK _ (fun j => f j * (1-fresh n j)) n fun j hj =>
    times (hm j hj) (minus ok_one (fresh_ok n hn hd j))
  have hp := hu n le_rfl
  have high : 501/1000 < p := by
    let a := useB n lag d n
    have g : (target.c:ℝ)+a.e < a.c := by exact_mod_cast g₂
    have h : (D:ℝ)*501/1000=(target.c:ℝ) := by norm_num [target,point,D]
    have l : |(D:ℝ)*p-a.c| ≤ a.e := hp
    rw [abs_le] at l
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith only [g,h,l]
  have hr : ok (rate n lag d) r := by
    unfold r
    rw [if_pos high]
    exact quot (minus hp target_ok) (minus hp hs) g₃
  refine ⟨high,?_⟩
  intro x hx i hi
  have hi' : i+lag ≤ n := by omega
  exact plus (times hr (fresh_ok n hn hd i))
    (times (minus ok_one hr) (plus (hc x hx _ hi')
      (quot (times (minus ok_one (hc x hx n le_rfl)) (minus (fresh_ok n hn hd i)
        (hu _ hi'))) (minus ok_one hp) g₄)))

lemma fourth {F : ℕ → ℕ → Ball} {T : ℕ → ℕ → ℝ}
    (h : tracks n F T) : tracks n (fun x i => sq (sq (F x i))) (fun x i => T x i ^ 4) := by
  intro x hx i hi
  change ok _ (T x i ^ 4)
  rw [show 4=2*2 by rfl,pow_mul]
  exact square (square (h x hx i hi))
def data (k : ℕ) : Prop :=
  good n lag (mass n (W n) (A n)) ∧
  good n lag (mass n (W n) (B n lag)) ∧
  good n lag (mass n (W n) (C n lag)) ∧
  good n lag (mass n (W n) (G n lag)) ∧
  good n lag (mass n (W n) (E n lag)) ∧
  good n lag (mass n (V n lag) (H n)) ∧
  good n lag (mass n (V n lag) (I n lag)) ∧
  good n lag (mass n (V n lag) (J n lag)) ∧
  good n lag (mass n (V n lag) (K n lag)) ∧
  2*n*((fin n lag k).c+(fin n lag k).e)+n*D < 2*k*D
instance (k : ℕ) : Decidable (data n lag k) := by unfold data; infer_instance
def test (k : ℕ) : Prop :=
  let w := fun _ : ℕ => 1/(n:ℝ)
  let start := fun x i : ℕ => if x ≤ i then fresh n i ^ 3 else 0
  let four := fun (T : ℕ → ℕ → ℝ) x i => T x i ^ 4
  let a := gate n lag w start
  let b := gate n lag w (four a.1)
  let c := gate n lag w (four b.1)
  let g := gate n lag w (four c.1)
  let e := gate n lag w (fun x i => if x ≤ i then g.1 x i ^ 3 else 0)
  let f := fun i => ∑ x ∈ range (i+1), w x * g.1 x i
  let v := delta f
  let h := gate n lag v (fun x i => if x ≤ i then fresh n i ^ 2 else 0)
  let b' := gate n lag v (four h.1)
  let c' := gate n lag v (four b'.1)
  let g' := gate n lag v (four c'.1)
  let p : ℝ := 501/1000
  p < a.2 ∧ p < b.2 ∧ p < c.2 ∧ p < g.2 ∧ p < e.2 ∧
  p < h.2 ∧ p < b'.2 ∧ p < c'.2 ∧ p < g'.2 ∧
    (∑ x ∈ range k, v x * g'.1 x (k-1)^2) + (1-(k:ℝ)/n) < 1/2

lemma bound (k : ℕ) (hn : 0<n)
    (hh : 2*n*(a.c+a.e)+n*D < 2*k*D) (h : ok a x) :
    x + (1 - (k:ℝ)/n) < 1/2 := by
  have u : 2*(n:ℝ)*((a.c:ℝ)+a.e)+n*D < 2*k*D := by exact_mod_cast hh
  have np : (0:ℝ) < n := by positivity
  have l := mul_le_mul_of_nonneg_left (abs_le.mp h).2 np.le
  apply lt_of_mul_lt_mul_left _ (mul_pos np dp).le
  rw [show ((n:ℝ)*D)*(x + (1 - (k:ℝ)/n))=(n:ℝ)*D*x+n*D-k*D by field_simp; ring]
  linarith only [l,u]
lemma checked (k : ℕ) (hn : 0<n) (hd : n ∣ D) (hl : lag ≤ 1) (hk : 0<k) (hkn : k≤n)
    (h : data n lag k) : test n lag k := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  unfold test
  intro w start four a b c g e f v h b' c' g' p
  have hw : within n (W n) w := fun _ _ => unit_ok n hn hd
  have ha : tracks n (A n) start := by
    intro x _ i _
    unfold A start
    split
    · exact cubed (fresh_ok n hn hd i)
    exact ok_zero
  have e1 : p < a.2 ∧ tracks n (response n lag (W n) (A n)) a.1 := step n lag hn hd hl hw ha h1
  have p1 := e1.1
  have t1 := e1.2
  have e2 : p < b.2 ∧ tracks n (response n lag (W n) (B n lag)) b.1 := step n lag hn hd hl hw (fourth n t1) h2
  have p2 := e2.1
  have t2 := e2.2
  have e3 : p < c.2 ∧ tracks n (response n lag (W n) (C n lag)) c.1 := step n lag hn hd hl hw (fourth n t2) h3
  have p3 := e3.1
  have t3 := e3.2
  have e4 : p < g.2 ∧ tracks n (response n lag (W n) (G n lag)) g.1 := step n lag hn hd hl hw (fourth n t3) h4
  have p4 := e4.1
  have t4 := e4.2
  have t4' : tracks n (R n lag) g.1 := t4
  have he : tracks n (E n lag) (fun x i => if x ≤ i then g.1 x i ^ 3 else 0) := by
    intro x hx i hi
    unfold E
    try dsimp only
    split
    · exact cubed (t4' x hx i hi)
    exact ok_zero
  have p5 : p < e.2 := (step n lag hn hd hl hw he h5).1
  have hf : within n (root n lag) f := by
    intro i hi
    exact sumOK _ (fun x => w x * g.1 x i) (i+1) fun x hx =>
      times (hw x (hx.trans_le hi)) (t4' x (hx.trans_le hi) i hi)
  have hv : within n (V n lag) v := fun i hi => diff_ok n hf i hi
  have hj : tracks n (H n) (fun x i => if x ≤ i then fresh n i ^ 2 else 0) := by
    intro x _ i _
    unfold H
    try dsimp only
    split
    · exact square (fresh_ok n hn hd i)
    exact ok_zero
  have e6 : p < h.2 ∧ tracks n (response n lag (V n lag) (H n)) h.1 := step n lag hn hd hl hv hj h6
  have p6 := e6.1
  have t6 := e6.2
  have e7 : p < b'.2 ∧ tracks n (response n lag (V n lag) (I n lag)) b'.1 := step n lag hn hd hl hv (fourth n t6) h7
  have p7 := e7.1
  have t7 := e7.2
  have e8 : p < c'.2 ∧ tracks n (response n lag (V n lag) (J n lag)) c'.1 := step n lag hn hd hl hv (fourth n t7) h8
  have p8 := e8.1
  have t8 := e8.2
  have e9 : p < g'.2 ∧ tracks n (response n lag (V n lag) (K n lag)) g'.1 := step n lag hn hd hl hv (fourth n t8) h9
  have p9 := e9.1
  have t9 := e9.2
  have t9' : tracks n (Y n lag) g'.1 := t9
  refine ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,?_⟩
  exact bound n k hn h10 (sumOK _ (fun x => v x * g'.1 x (k-1)^2) k fun x hx =>
    times (hv x (hx.trans_le hkn)) (square (t9' x (hx.trans_le hkn) _ ((Nat.sub_lt hk (by decide : 0<1)).trans_le hkn))))
end
end NestRank
set_option maxHeartbeats 650000

theorem condorcet_rank_nested_obstruction :
  let fresh := fun (n i : ℕ) => ((i:ℝ)+1)*(1/(n:ℝ))
  let delta := fun (F : ℕ → ℝ) (i : ℕ) => if i=0 then F i else F i-F (i-1)
  let gate := fun (n lag : ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) =>
    let d := fun i => ∑ x ∈ Finset.range n, w x * delta (F x) i
    let q' := fun j => if j+1<n+lag then (1/(n:ℝ)) / max (1/(n:ℝ)) (d j) else 0
    let copy := fun x i => ∑ j ∈ Finset.range i, delta (F x) j * q' j
    let used := fun i => ∑ j ∈ Finset.range i, d j * q' j
    let p := used n
    let s := ∑ j ∈ Finset.range n, d j * (1-fresh n j)
    let r := if 501/1000 < p then (p-501/1000)/(p-s) else 0
    (fun x i => r*fresh n i + (1-r)*(copy x (i+lag) +
      (1-copy x n)*(fresh n i-used (i+lag))/(1-p)), p)
  let test := fun (n lag k : ℕ) =>
    let w := fun _ : ℕ => 1/(n:ℝ)
    let start := fun x i : ℕ => if x ≤ i then fresh n i ^ 3 else 0
    let four := fun (T : ℕ → ℕ → ℝ) x i => T x i ^ 4
    let a := gate n lag w start
    let b := gate n lag w (four a.1)
    let c := gate n lag w (four b.1)
    let g := gate n lag w (four c.1)
    let e := gate n lag w (fun x i => if x ≤ i then g.1 x i ^ 3 else 0)
    let f := fun i => ∑ x ∈ Finset.range (i+1), w x * g.1 x i
    let v := delta f
    let h := gate n lag v (fun x i => if x ≤ i then fresh n i ^ 2 else 0)
    let b' := gate n lag v (four h.1)
    let c' := gate n lag v (four b'.1)
    let g' := gate n lag v (four c'.1)
    let p : ℝ := 501/1000
    p < a.2 ∧ p < b.2 ∧ p < c.2 ∧ p < g.2 ∧ p < e.2 ∧
    p < h.2 ∧ p < b'.2 ∧ p < c'.2 ∧ p < g'.2 ∧
      (∑ x ∈ Finset.range k, v x * g'.1 x (k-1)^2) + (1-(k:ℝ)/n) < 1/2
  test 10 1 6 := by
  intro fresh delta gate test
  have eq : test = NestRank.test := by
    unfold test
    rw [show gate=NestRank.gate from rfl, show fresh=NestRank.fresh from rfl,
        show delta=NestRank.delta from rfl]
    rfl
  rw [eq]
  exact NestRank.checked 10 1 6 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide +kernel)
