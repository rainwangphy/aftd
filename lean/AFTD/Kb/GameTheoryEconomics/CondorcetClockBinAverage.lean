import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTickTable
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTickObstruction
import AFTD.Kb.Physics.Time

/-!
# condorcet_clock_bin_average

Topic: social_choice   Node: 7670e0b6ab6c

Provenance: helper lemma. OP-4157, IN-2587. Testing the four-child fold rule for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The finite analysis and integer pricing experiment 74547 are in state/campaigns/condorcet_four_tools/finite_floor.md.

Consider a finite iteration of monotone grid distributions with small early mass and a seed in every later bin. Assume the two multiplicative lower bounds on the cumulative values and jumps and the upper bound on cumulative growth. The average satisfies the saturation and weighted deficit inequalities for the prescribed floor.
-/

open Finset ClockGroups
set_option maxHeartbeats 4800000
set_option maxRecDepth 4200
noncomputable section
namespace ClockBin
variable {h c a : ℝ} {m k M : ℕ}

def P (x : ℝ) := (1+(1-x))*(1+(1-x)^2)
def S (x : ℝ) := 4*(1-x)^3
def avg (m : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range m, f j) / (m:ℝ)
def col (m : ℕ) (F : ℕ → ℕ → ℝ) (n : ℕ) := avg m fun j => F j n
def δ (h : ℝ) := h^3

lemma avg_mono {f q : ℕ → ℝ} (e : ∀ j < m, f j ≤ q j) : avg m f ≤ avg m q :=
  div_le_div_of_nonneg_right (sum_le_sum fun j hj => e j (mem_range.mp hj)) (by positivity)

lemma avg_const (p : 0 < (m:ℝ)) (x : ℝ) : avg m (fun _ => x) = x := by
  simp [avg,mul_div_cancel_left₀ _ p.ne']

lemma avg_bd (p : 0 < (m:ℝ)) {f : ℕ → ℝ} (b : ∀ j < m, f j ∈ Set.Icc (0:ℝ) 1) :
    avg m f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(avg_const p 0).symm.trans_le (avg_mono fun j hj => (b j hj).1),
   (avg_mono (q:=fun _ => 1) (fun j hj => (b j hj).2)).trans_eq (avg_const p 1)⟩

lemma avg_add (f q : ℕ → ℝ) : avg m (fun j => f j+q j) = avg m f+avg m q := by
  simp [avg,sum_add_distrib,add_div]
lemma avg_sub (f q : ℕ → ℝ) : avg m (fun j => f j-q j) = avg m f-avg m q := by
  simp [avg,sum_sub_distrib,sub_div]
lemma avg_mul (x : ℝ) (f : ℕ → ℝ) : avg m (fun j => x*f j) = x*avg m f := by
  simp only [avg,←mul_sum,mul_div_assoc]

lemma linear (p : 0 < (m:ℝ)) (f : ℕ → ℝ) (b d : ℝ) :
    avg m (fun j => b + d*(f j-avg m f)) = b := by
  rw [avg_add,avg_const p,avg_mul,avg_sub,avg_const p,sub_self,mul_zero,add_zero]

lemma shape (p : 0 < (m:ℝ)) (f : ℕ → ℝ) (b : ∀ j < m, f j ∈ Set.Icc (0:ℝ) 1) :
    P (avg m f) ≤ avg m (fun j => P (f j)) ∧
    S (avg m f) ≤ avg m (fun j => S (f j)) ∧ avg m (fun j => g (f j)) ≤ g (avg m f) := by
  let y := avg m f
  have yy : 0 ≤ 1-y := sub_nonneg.mpr (avg_bd p b).2
  have point (j) (hj : j < m) :
      P y + (-(1+2*(1-y)+3*(1-y)^2))*(f j-y) ≤ P (f j) ∧
      S y + (-12*(1-y)^2)*(f j-y) ≤ S (f j) ∧
      g (f j) ≤ g y + (4*(1-y)^3)*(f j-y) := by
    have a : 0 ≤ 1-f j := sub_nonneg.mpr (b j hj).2
    have e1 : 0 ≤ (f j-y)^2*(1+(1-f j)+2*(1-y)) := by positivity
    have e2 : 0 ≤ (f j-y)^2*((1-f j)+2*(1-y)) := by positivity
    have e3 : 0 ≤ (f j-y)^2*((1-f j)^2+2*(1-f j)*(1-y)+3*(1-y)^2) := by positivity
    unfold P S ClockGroups.g
    exact ⟨by linarith only [e1],by linarith only [e2],by linarith only [e3]⟩
  exact ⟨(linear p f (P y) _).symm.trans_le (avg_mono fun j hj => (point j hj).1),
    (linear p f (S y) _).symm.trans_le (avg_mono fun j hj => (point j hj).2.1),
    (avg_mono fun j hj => (point j hj).2.2).trans_eq (linear p f (g y) _)⟩

lemma logStep {δ w x y : ℝ} (d : 0 < δ) (ds : δ ≤ 1/10)
    (wl : 0 ≤ w) (wh : w ≤ 4) (xp : 0 < x)
    (l : x + δ*((w-1-δ)*x) ≤ y) :
    0 < y ∧ δ*(w-1-20*δ) ≤ Real.log y-Real.log x := by
  let z := δ*(w-1-δ)
  have b : -2*δ ≤ z ∧ z ≤ 3*δ := by
    unfold z
    constructor <;> nlinarith
  have zp : 0 < 1+z := by linarith
  have ratio : (1+z)*x ≤ y := by unfold z; linarith only [l]
  have yp := (mul_pos zp xp).trans_le ratio
  refine ⟨yp,?_⟩
  have e1 := Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
  rw [Real.log_inv] at e1
  have sq : z^2 ≤ 9*δ^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 3*δ-z by linarith) (show 0 ≤ 3*δ+z by linarith)]
  have low : (1+z)⁻¹ ≤ 1-z+19*δ^2 := by
    rw [inv_le_iff_one_le_mul₀ zp]
    linarith only [sq,mul_nonneg (sq_nonneg δ) (show 0 ≤ z+1/2 by linarith),sq_nonneg δ]
  have e2 := Real.log_le_log (mul_pos zp xp) ratio
  rw [Real.log_mul zp.ne' xp.ne'] at e2
  have ez : δ*(w-1-20*δ) = z-19*δ^2 := by unfold z; ring
  linarith only [e1,e2,ez,low]

structure Time (h : ℝ) (m : ℕ) : Prop where
  pos : 0 < h
  small : h ≤ 1/10000
  length : (m:ℝ)*h^12 = 1

lemma Time.mp (s : Time h m) : 0 < (m:ℝ) := by
  by_contra! h'
  have := mul_nonpos_of_nonpos_of_nonneg h' (pow_nonneg s.pos.le 12)
  linarith [s.length]

lemma Time.ds (s : Time h m) : 0 < δ h ∧ δ h ≤ h^2/10000 := by
  have p := s.pos
  unfold δ
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right s.small (sq_nonneg h)]⟩

lemma no_regret (s : Time h m) (f w : ℕ → ℝ) (init : h^6 ≤ f 0) (last : f m ≤ 1)
    (b : ∀ j < m, 0 ≤ w j ∧ w j ≤ 4)
    (act : ∀ j < m, f j+δ h*((w j-1-δ h)*f j) ≤ f (j+1)) :
    avg m w ≤ 1+h^2/100 := by
  have hp := s.pos
  have d := s.ds
  have ds : δ h ≤ 1/10 := by nlinarith [s.small]
  have fp (j : ℕ) (hj : j ≤ m) : 0 < f j := by
    induction j with
    | zero => exact (by positivity : 0 < h^6).trans_le init
    | succ j ih => exact (logStep d.1 ds (b j hj).1 (b j hj).2 (ih (by omega)) (act j hj)).1
  have t := sum_le_sum (s:=range m) (fun j hj => (logStep d.1 ds (b j (mem_range.mp hj)).1
    (b j (mem_range.mp hj)).2 (fp j (mem_range.mp hj).le) (act j (mem_range.mp hj))).2)
  rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,sum_range_sub (fun i => Real.log (f i))] at t
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr (fp 0 (Nat.zero_le _)))
  rw [Real.log_inv] at a
  have u := Real.log_nonpos (fp m le_rfl).le last
  have r : (f 0)⁻¹ ≤ δ h*m*δ h := by
    apply le_trans (inv_anti₀ (by positivity : 0 < h^6) init)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    unfold δ
    linarith only [s.length]
  have p := s.mp
  unfold avg
  apply (div_le_iff₀ p).mpr
  apply le_of_mul_le_mul_left _ d.1
  linarith only [r,t,u,a,mul_le_mul_of_nonneg_left d.2 (mul_pos d.1 p).le,
    mul_nonneg (mul_pos d.1 p).le (sq_nonneg h)]

def Psec (x : ℝ) := 1+(1-x)+(1-x)^2+(1-x)^3
lemma poly (x) : P x = Psec x := by unfold P Psec; ring
lemma relation (x) : ClockGroups.g x = x*P x := by unfold ClockGroups.g P; ring
lemma decr {z r : ℝ} (zr : z ≤ r) (ru : r ≤ 1) : P r+(r-z) ≤ P z := by
  rw [poly,poly]
  have a := sub_nonneg.mpr ru
  have l := sub_le_sub_left zr 1
  unfold Psec
  linarith only [pow_le_pow_left₀ a l 2,pow_le_pow_left₀ a l 3]

lemma slope {x z r : ℝ} (xp : 0 ≤ x) (zr : z ≤ r) (r0 : 0 ≤ r) (ru : r ≤ 1)
    (s : 1 ≤ x*S r) : 1+(r-z) ≤ x*S z := by
  have l : 0 ≤ 1-r := sub_nonneg.mpr ru
  have d := mul_le_mul_of_nonneg_left (show (1-r)^3 ≤ (1-r)^2 by
    simpa only [pow_succ (1-r) 2] using mul_le_of_le_one_right (sq_nonneg (1-r)) (show 1-r ≤ 1 by linarith)) xp
  have a := mul_le_mul_of_nonneg_right (show 1 ≤ 4*x*(1-r)^2 by unfold S at s; linarith only [d,s])
    (sub_nonneg.mpr zr)
  have y := sub_nonneg.mpr zr
  have e : 0 ≤ x*(r-z)*(2*(1-r)^2+3*(1-r)*(r-z)+(r-z)^2) := by positivity
  unfold S at s ⊢
  linarith only [e,s,a]

structure Target (c x y : ℝ) : Prop where
  bd : y ∈ Set.Icc (0:ℝ) 1
  first : c*P y ≤ 1
  second : x*S y ≤ 1
  tight : c*P y = 1 ∨ x*S y = 1

lemma target (cl : 32/100 ≤ c) (cu : c ≤ 1) (x : ℝ) : ∃ y, Target c x y := by
  let f (v : ℝ) := max (c*P v) (x*S v)
  have ct : ContinuousOn f (Set.Icc 0 1) := by unfold f P S; fun_prop
  have a : 1 ≤ f 0 := le_max_of_le_left (by norm_num [P]; linarith)
  have b : f 1 ≤ 1 := by unfold f; norm_num [P,S]; simpa using cu
  obtain ⟨y,hy,h⟩ := intermediate_value_Icc' zero_le_one ct (show (1:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨b,a⟩)
  unfold f at h
  refine ⟨y,hy,(le_max_left _ _).trans_eq h,(le_max_right _ _).trans_eq h,?_⟩
  rcases le_total (c*P y) (x*S y) with l|l
  · exact Or.inr ((max_eq_right l).symm.trans h)
  exact Or.inl ((max_eq_left l).symm.trans h)

lemma Target.half {x y : ℝ} (v : Target c x y) (cl : 32/100 ≤ c) : 1/2 ≤ g y := by
  have l : 16/100 ≤ y := by
    by_contra! bad
    have e := decr bad.le (by norm_num)
    have aux := v.first
    unfold P at aux
    norm_num [P] at e
    have a := mul_le_mul_of_nonneg_left e (show 0 ≤ c by linarith)
    linarith only [a,aux,cl,mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr bad.le)]
  exact le_trans (by norm_num [ClockGroups.g]) (gm l v.bd.2)

lemma Target.maximum {x y r : ℝ} (v : Target c x y) (cp : 0 < c) (xp : 0 ≤ x)
    (br : r ∈ Set.Icc (0:ℝ) 1) (pr : c*P r ≤ 1) :
    x*g r-r ≤ x*g y-y := by
  rcases le_or_gt y r with e|e
  · have l : g r-g y ≤ S y*(r-y) := (TickTable.secant e br.2).2
    linarith only [mul_le_mul_of_nonneg_left l xp,
      mul_le_mul_of_nonneg_right v.second (sub_nonneg.mpr e)]
  rcases v.tight with u|u
  · have h := mul_le_mul_of_nonneg_left (decr e.le v.bd.2) cp.le
    linarith only [h,u,pr,mul_pos cp (sub_pos.mpr e)]
  have l : S y*(y-r) ≤ g y-g r := by
    have a := sub_nonneg.mpr v.bd.2
    have b := sub_nonneg.mpr e.le
    have e1 : 0 ≤ (y-r)^2*(6*(1-y)^2+4*(y-r)*(1-y)+(y-r)^2) := by positivity
    unfold ClockGroups.g S
    linarith only [e1]
  have eq := congrArg (fun z => z*(y-r)) u
  linarith only [eq,mul_le_mul_of_nonneg_left l xp]

lemma propagate {x z Z f A I : ℝ} (cp : 0 < c) (hp : 0 < h) (hs : h ≤ 1/10000)
    (cx : c ≤ x) (p : Target c x z) (q : Target c (x+h) Z)
    (lower : z ≤ f+h^2) (upper : f+I ≤ (x+h)*A+h^2)
    (prev : c*(x*g z-z-I) ≤ h*((52/100+g z)*(x+h)-102/100*c)) :
    c*((x+h)*g Z-Z-(I+h*A)) ≤ h*((52/100+g Z)*(x+h+h)-102/100*c) := by
  have xp := cp.trans_le cx
  have b := p.maximum cp xp.le q.bd q.first
  have r := q.maximum cp (add_pos xp hp).le p.bd p.first
  have e : g z ≤ g Z := by apply le_of_mul_le_mul_left _ hp; linarith only [b,r]
  have top : g z+2*h ≤ 102/100 := by
    have a : g z ≤ 1 := sub_le_self _ (by positivity)
    linarith
  have u : (x+h)*(x*g z-z-I+h*(g Z-A)) ≤
      (x+h+h)*(x*g z-z-I)+h*((x+h)*(g Z-g z)+h*(102/100)) := by
    linarith only [mul_le_mul_of_nonneg_left lower hp.le,mul_le_mul_of_nonneg_left upper hp.le,
      mul_le_mul_of_nonneg_left top (sq_nonneg h)]
  have w := mul_le_mul_of_nonneg_right (show c ≤ x+h+h by linarith)
    (show 0 ≤ h*(x+h)*(g Z-g z) from mul_nonneg (by positivity) (sub_nonneg.mpr e))
  apply le_of_mul_le_mul_left _ (show 0 < x+h by positivity)
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (x+h)*c by positivity),
    mul_le_mul_of_nonneg_left u cp.le,
    mul_le_mul_of_nonneg_left prev (show 0 ≤ x+h+h by positivity),w]

structure Flow (h : ℝ) (m k M : ℕ) (F : ℕ → ℕ → ℝ) : Prop where
  t : Time h m
  cl : 32/100 ≤ X h k
  high : X h M ≤ 1
  le : k ≤ M
  valid : ∀ j ≤ m, Monotone (F j) ∧ ∀ n, F j n ∈ Set.Icc (0:ℝ) 1
  early : ∀ j < m, ∀ n < k, F j n ≤ error
  init : ∀ n, k ≤ n → n ≤ M → h^6 ≤ F 0 n - F 0 (n-1)
  floor : ∀ j < m, ∀ n, k ≤ n → n ≤ M →
    F j n+δ h*((X h k * P (F j n)-1-δ h)*F j n) ≤ F (j+1) n
  slope : ∀ j < m, ∀ n, k ≤ n → n ≤ M →
    let b := F j n-F j (n-1)
    b+δ h*((X h n * S (F j n)-1-δ h)*b) ≤ F (j+1) n-F (j+1) (n-1)
  upper : ∀ j < m, ∀ n, k ≤ n → n ≤ M →
    F (j+1) n-F j n ≤ δ h*((X h n+h)*g (F j n)+h^3-F j n-I h (hit F j) n)

variable {F : ℕ → ℕ → ℝ}

lemma Flow.bd (p : Flow h m k M F) (n : ℕ) : col m F n ∈ Set.Icc (0:ℝ) 1 :=
  avg_bd p.t.mp fun j hj => (p.valid j hj.le).2 n
lemma Flow.cp (p : Flow h m k M F) : 0 < X h k := lt_of_lt_of_le (by norm_num) p.cl
lemma Flow.cu (p : Flow h m k M F) : X h k ≤ 1 := ((xm p.t.pos).monotone p.le).trans p.high

lemma Flow.bound (p : Flow h m k M F) (n : ℕ) (kn : k ≤ n) (nm : n ≤ M) :
    X h k*P (col m F n) ≤ 1+h^2/100 ∧ X h n*S (col m F n) ≤ 1+h^2/100 := by
  have nx : X h n ≤ 1 := ((xm p.t.pos).monotone nm).trans p.high
  have xp := ClockGroups.xp p.t.pos n
  have eq := shape p.t.mp (fun j => F j n) (fun j hj => (p.valid j hj.le).2 n)
  have pd (j : ℕ) (hj : j < m) : 0 ≤ P (F j n) ∧ P (F j n) ≤ 4 ∧
      0 ≤ S (F j n) ∧ S (F j n) ≤ 4 := by
    obtain ⟨a,b⟩ := (p.valid j hj.le).2 n
    have u := sub_nonneg.mpr b
    have top : 1-F j n ≤ 1 := by linarith
    have z := pow_le_one₀ u top (n:=3)
    unfold S
    rw [poly]
    unfold Psec
    exact ⟨by positivity,by linarith [pow_le_one₀ u top (n:=2)],by positivity,by linarith⟩
  constructor
  · apply (mul_le_mul_of_nonneg_left eq.1 p.cp.le).trans
    rw [←avg_mul]
    apply no_regret p.t (fun j => F j n)
    · linarith only [p.init n kn nm,((p.valid 0 (Nat.zero_le _)).2 (n-1)).1]
    · exact ((p.valid m le_rfl).2 n).2
    · intro j hj
      obtain ⟨a,b,_⟩ := pd j hj
      exact ⟨mul_nonneg p.cp.le a,(mul_le_of_le_one_left a p.cu).trans b⟩
    exact fun j hj => p.floor j hj n kn nm
  · apply (mul_le_mul_of_nonneg_left eq.2.1 xp).trans
    rw [←avg_mul]
    apply no_regret p.t (fun j => F j n-F j (n-1))
    · exact p.init n kn nm
    · exact (sub_le_self _ ((p.valid m le_rfl).2 (n-1)).1).trans ((p.valid m le_rfl).2 n).2
    · intro j hj
      obtain ⟨_,_,a,b⟩ := pd j hj
      exact ⟨mul_nonneg xp a,(mul_le_of_le_one_left a nx).trans b⟩
    exact fun j hj => p.slope j hj n kn nm

lemma Flow.lower (p : Flow h m k M F) (n : ℕ) (kn : k ≤ n) (nm : n ≤ M)
    (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (cond : 1 ≤ X h k*P r ∨ 1 ≤ X h n*S r) :
    r ≤ col m F n+h^2 := by
  obtain ⟨a,b⟩ := p.bound n kn nm
  by_contra! bad
  have l : col m F n ≤ r := by linarith [sq_nonneg h]
  rcases cond with h1|h1
  · have q := mul_le_mul_of_nonneg_left (decr l hr.2) p.cp.le
    linarith only [mul_lt_mul_of_pos_left bad p.cp,q,a,h1,
      mul_le_mul_of_nonneg_right p.cl (sq_nonneg h),sq_nonneg h]
  have q := ClockBin.slope (ClockGroups.xp p.t.pos n) l hr.1 hr.2 h1
  linarith only [bad,b,q,sq_nonneg h]

lemma exchange (h : ℝ) (m n : ℕ) (F : ℕ → ℕ → ℝ) :
    avg m (fun j => I h (hit F j) n) = I h (col m (hit F)) n := by
  simp only [avg,I,col,←sum_div,←mul_sum]
  rw [sum_comm]
  ring

lemma Flow.price (p : Flow h m k M F) (n : ℕ) (kn : k ≤ n) (nm : n ≤ M) :
    col m F n+I h (col m (hit F)) n ≤ (X h n+h)*col m (hit F) n+h^2 := by
  have e := avg_mono (m:=m) (f:=fun j => F (j+1) n-F j n)
    (q:=fun j => δ h*((X h n+h)*hit F j n+h^3-F j n-I h (hit F j) n))
    (fun j hj => p.upper j hj n kn nm)
  rw [avg_mul,avg_sub _ (fun j => I h (hit F j) n),exchange,
    avg_sub (fun j => (X h n+h)*hit F j n+h^3) (fun j => F j n),
    avg_add,avg_const p.t.mp,avg_mul] at e
  rw [avg,sum_range_sub (fun j => F j n)] at e
  have lo : -(1:ℝ) ≤ F m n-F 0 n := by
    linarith only [((p.valid m le_rfl).2 n).1,((p.valid 0 (Nat.zero_le _)).2 n).2]
  have ep := (div_le_iff₀ p.t.mp).mp e
  have hp := p.t.pos
  have a : 1 ≤ (m:ℝ)*δ h*(h^2-h^3) := by
    have l : h^7+h ≤ 1 := by
      have s := p.t.small
      linarith [pow_le_of_le_one hp.le (by linarith : h ≤ 1) (by decide : 7 ≠ 0)]
    have b := mul_le_mul_of_nonneg_left l (show 0 ≤ (m:ℝ)*h^5 by positivity)
    unfold δ
    linarith only [b,p.t.length]
  apply le_of_mul_le_mul_left _ (mul_pos p.t.mp p.t.ds.1)
  unfold col
  unfold col at ep
  linarith only [a,lo,ep]

def gap (F : ℕ → ℕ → ℝ) (m : ℕ) (h : ℝ) (k n : ℕ) (y : ℝ) :=
  X h k*(X h n*g y-y-I h (col m (hit F)) n) ≤
    h*((52/100+g y)*(X h n+h)-102/100*X h k)

lemma Flow.primitive (p : Flow h m k M F) (n : ℕ) (kn : k ≤ n) (nm : n ≤ M) :
    ∃ y, Target (X h k) (X h n) y ∧ gap F m h k n y := by
  induction n, kn using Nat.le_induction with
  | base =>
    obtain ⟨y,hy⟩ := target p.cl p.cu (X h k)
    refine ⟨y,hy,?_⟩
    have l : X h k*g y ≤ y := by
      rw [relation]
      linarith only [mul_le_mul_of_nonneg_left hy.first hy.bd.1]
    have q : 0 ≤ I h (col m (hit F)) k := by
      refine mul_nonneg p.t.pos.le (sum_nonneg fun j _ => ?_)
      exact (avg_const p.t.mp 0).symm.trans_le (avg_mono fun i hi =>
        (ge ((p.valid i hi.le).2 j)).1)
    unfold gap
    apply le_trans (b:=0)
    · exact mul_nonpos_of_nonneg_of_nonpos p.cp.le (by linarith)
    · have h1 := p.t.pos
      have h2 := p.cp
      have a := mul_le_mul_of_nonneg_right (hy.half p.cl) (show 0 ≤ X h k+h by positivity)
      exact mul_nonneg h1.le (by linarith)
  | succ n kn ih =>
    have l : n ≤ M := by omega
    obtain ⟨y,p1,b⟩ := ih l
    obtain ⟨Y,q⟩ := target p.cl p.cu (X h (n+1))
    refine ⟨Y,q,?_⟩
    have r := p.lower n kn l y p1.bd (p1.tight.imp (fun e => e.ge) (fun e => e.ge))
    have e : X h (n+1) = X h n+h := by simp [X,add_mul]
    rw [e] at q
    have a := propagate p.cp p.t.pos p.t.small ((xm p.t.pos).monotone kn) p1 q r
      (p.price n kn l) b
    unfold gap
    rw [e,show I h (col m (hit F)) (n+1) =
        I h (col m (hit F)) n+h*col m (hit F) n by rw [I,I,sum_range_succ,mul_add]]
    exact a
lemma Flow.out (p : Flow h m k M F) (n : ℕ) (kn : k ≤ n) (nm : n ≤ M)
    (ap : 32/100 ≤ a) (ac : a ≤ X h k) (ca : X h k ≤ a+h)
    (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (pr : (a+1/10000)*P r ≤ 1) :
    X h n*a*(g r-g (col m F n)) ≤ (r-col m F n)*a+(18/100000)*X h n := by
  obtain ⟨z,q,b⟩ := p.primitive n kn nm
  have xp := ClockGroups.xp p.t.pos n
  have cj : X h k ≤ X h n := (xm p.t.pos).monotone kn
  have r0 := sub_nonneg.mpr hr.2
  have l := q.maximum p.cp xp hr ((mul_le_mul_of_nonneg_right
    (show X h k ≤ a+1/10000 by linarith [p.t.small]) (show 0 ≤ P r by unfold P; positivity)).trans pr)
  have u := (shape p.t.mp (fun j => F j n) (fun j hj => (p.valid j hj.le).2 n)).2.2
  change col m (hit F) n ≤ g (col m F n) at u
  have y : g (col m F n) ≤ 1 := sub_le_self _ (by positivity)
  have x : g z ≤ 1 := sub_le_self _ (by positivity)
  have hp := p.t.pos
  have small := p.t.small
  have c := p.price n kn nm
  have cr : col m F n + I h (col m (hit F)) n ≤ X h n*g (col m F n)+h+h^2 := by
    linarith only [c,mul_le_mul_of_nonneg_left u (show 0 ≤ X h n+h by positivity),
      mul_le_mul_of_nonneg_left y hp.le]
  unfold gap at b
  have prev : X h k*((X h n*g r-r)-(X h n*g (col m F n)-col m F n)) ≤ (18/100000)*X h n := by
    have h1 : 152/100*(X h n+h) ≤ 18/10*X h n := by linarith [p.cl]
    have h2 := mul_le_mul_of_nonneg_left x (show 0 ≤ h*(X h n+h) by positivity)
    have h3 := mul_le_mul_of_nonneg_right small (show 0 ≤ 18/10*X h n by positivity)
    have h4 := mul_le_mul_of_nonneg_right (show h ≤ 2/100 by linarith)
      (show 0 ≤ h*X h k from mul_nonneg hp.le p.cp.le)
    linarith only [b,h2,h3,h4,mul_le_mul_of_nonneg_left h1 hp.le,
      mul_le_mul_of_nonneg_left l p.cp.le,mul_le_mul_of_nonneg_left cr p.cp.le]
  let D := (X h n*g r-r)-(X h n*g (col m F n)-col m F n)
  have e : a*D ≤ (18/100000)*X h n := by
    rcases le_total D 0 with m|m
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) m).trans (by positivity)
    exact (mul_le_mul_of_nonneg_right ac m).trans prev
  unfold D at e
  linarith only [e]

def profile (h a : ℝ) (M : ℕ) (Z : ℕ → ℝ) := ∀ n ≤ M,
    Z n ∈ Set.Icc (0:ℝ) 1 ∧ (X h n < a → Z n ≤ error) ∧
    (a ≤ X h n →
      (∀ r ∈ Set.Icc (0:ℝ) 1, 1 ≤ a*P r ∨ 1 ≤ X h n*S r → r ≤ Z n+1/1000000) ∧
      ∀ r ∈ Set.Icc (0:ℝ) 1, (a+1/10000)*P r ≤ 1 →
        X h n*a*(g r-g (Z n)) ≤ (r-Z n)*a+(18/100000)*X h n)

lemma Flow.profile (p : Flow h m k M F) (ap : 32/100 ≤ a)
    (ac : a ≤ X h k) (ca : X h k < a+h) : ClockBin.profile h a M (col m F) := by
  intro n hn
  refine ⟨p.bd n,?_,?_⟩
  · intro l
    have nk := (xm p.t.pos).lt_iff_lt.mp (l.trans_le ac)
    exact (avg_mono (q:=fun _ => error) (fun j hj => p.early j hj n nk)).trans_eq (avg_const p.t.mp _)
  intro l
  have kn : k ≤ n := by
    by_contra! bad
    have e := (xm p.t.pos).monotone (show n+1 ≤ k from bad)
    rw [show X h (n+1) = X h n+h by simp [X,add_mul]] at e
    linarith
  refine ⟨?_,p.out n kn hn ap ac ca.le⟩
  intro r hr e
  have r0 := sub_nonneg.mpr hr.2
  have s := p.lower n kn hn r hr (e.imp_left (fun o =>
    o.trans (mul_le_mul_of_nonneg_right ac (show 0 ≤ P r by unfold P; positivity))))
  linarith only [s,pow_le_pow_left₀ p.t.pos.le p.t.small 2]
end ClockBin
end
open ClockBin

theorem condorcet_clock_bin_average (h a : ℝ) (m k M : ℕ) (F : ℕ → ℕ → ℝ)
    (hp : 0 < h) (hs : h ≤ 1/10000) (length : m*h^12 = 1)
    (ap : 32/100 ≤ a) (ac : a ≤ k*h) (ca : k*h < a+h) (km : k ≤ M) (top : M*h ≤ 1) :
    let g := fun x : ℝ => 1-(1-x)^4
    let P := fun x : ℝ => (1+(1-x))*(1+(1-x)^2)
    let S := fun x : ℝ => 4*(1-x)^3
    let x := fun n : ℕ => (n:ℝ)*h
    let e : ℝ := 1/10000000000000000
    (∀ j ≤ m, Monotone (F j) ∧ ∀ n, F j n ∈ Set.Icc (0:ℝ) 1) →
    (∀ j < m, ∀ n < k, F j n ≤ e) →
    (∀ n, k ≤ n → n ≤ M → h^6 ≤ F 0 n-F 0 (n-1)) →
    (∀ j < m, ∀ n, k ≤ n → n ≤ M →
      F j n+h^3*((x k * P (F j n)-1-h^3)*F j n) ≤ F (j+1) n) →
    (∀ j < m, ∀ n, k ≤ n → n ≤ M →
      let b := F j n-F j (n-1)
      b+h^3*((x n * S (F j n)-1-h^3)*b) ≤ F (j+1) n-F (j+1) (n-1)) →
    (∀ j < m, ∀ n, k ≤ n → n ≤ M →
      F (j+1) n-F j n ≤ h^3*((x n+h)*g (F j n)+h^3-F j n-
        h*(∑ i ∈ Finset.range n, g (F j i)))) →
    let Z := fun n => (∑ j ∈ Finset.range m, F j n) / (m:ℝ)
    ∀ n ≤ M, Z n ∈ Set.Icc (0:ℝ) 1 ∧ (x n < a → Z n ≤ e) ∧
      (a ≤ x n →
        (∀ r ∈ Set.Icc (0:ℝ) 1, 1 ≤ a*P r ∨ 1 ≤ x n*S r → r ≤ Z n+1/1000000) ∧
        ∀ r ∈ Set.Icc (0:ℝ) 1, (a+1/10000)*P r ≤ 1 →
          x n*a*(g r-g (Z n)) ≤ (r-Z n)*a+(18/100000)*x n) := by
  intro g' P' S' x e valid early init floor slope upper
  have f : Flow h m k M F :=
    ⟨⟨hp,hs,length⟩,ap.trans ac,top,km,valid,early,init,floor,slope,upper⟩
  exact f.profile ap ac ca
