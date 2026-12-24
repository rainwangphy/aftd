import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.Tcs.Code

/-!
# condorcet_clock_endpoint_prices

Topic: social_choice   Node: 5b1db750bb45

Provenance: helper lemma. OP-4157, IN-2719. Independent clock histories, experiment 77173. See state/campaigns/condorcet_four_tools/clock_mean.md.

For positive z and r at most one with z times the clock denominator equal to .42r, take any four inactive inputs among the minimum feasible mass, the kink, .58 and one. At those endpoints the intercept times rescaled suffix price plus the adjusted tangent coefficient times prefix price, less .50015 times available mass, is at least .0001.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open Finset
namespace ClockCert
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def radix : ℕ := 2^1024
structure Code where
  p : ℕ
  m : ℕ
  v : ℝ → ℝ
  valid : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
    (∀ x, v x = ∑ i, x ^ e i) ∧ p = ∑ i, radix ^ e i ∧ m = Fintype.card ι

def const (n : ℕ) : Code where
  p := n
  m := n
  v _ := n
  valid := by exact ⟨Fin n,inferInstance,fun _ => 0,by simp⟩
def input : Code where
  p := radix
  m := 1
  v x := x
  valid := by exact ⟨Unit,inferInstance,fun _ => 1,by simp⟩
instance : Add Code where
  add a b := {
    p := a.p+b.p
    m := a.m+b.m
    v := fun x => a.v x+b.v x
    valid := by
      obtain ⟨ι,I,e,hp,hm,hd⟩ := a.valid
      obtain ⟨κ,J,f,hq,hn,hu⟩ := b.valid
      exact ⟨ι ⊕ κ,inferInstance,Sum.elim e f,by simp [hp,hq,hm,hn,hd,hu,Fintype.sum_sum_type]⟩ }
instance : Mul Code where
  mul a b := {
    p := a.p*b.p
    m := a.m*b.m
    v := fun x => a.v x*b.v x
    valid := by
      obtain ⟨ι,I,e,hp,hm,hd⟩ := a.valid
      obtain ⟨κ,J,f,hq,hn,hu⟩ := b.valid
      exact ⟨ι × κ,inferInstance,fun t => e t.1 + f t.2,
        by simp [hp,hq,hm,hn,hd,hu,Fintype.sum_prod_type,pow_add,sum_mul,mul_sum]; exact ⟨fun _ => sum_comm,sum_comm⟩⟩ }

lemma small_digits {ι : Type} [Fintype ι] (e : ι → ℕ)
    (hm : Fintype.card ι < radix) (i : ℕ) :
    let B : ℕ := radix
    let r := (∑ j, B^(e j)) % (B^(i+1))
    r < radix * B^i ∧ r / B^i = (univ.filter (fun j => e j = i)).card := by
  classical
  intro B r
  have hb : 1 < B := by unfold B radix; decide
  have hp : 0 < B^i := by positivity
  let g := fun j => (B^e j) % (B^(i+1))
  have hg (j : ι) : g j ≤ B^i := by
    rcases Nat.lt_or_ge i (e j) with hj|hj
    · simp [g,Nat.mod_eq_zero_of_dvd (pow_dvd_pow B hj)]
    exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by omega) hj)
  have hsum : ∑ j, g j < radix * B^i := by
    calc
      _ ≤ ∑ _j : ι, B^i := sum_le_sum (fun j _ => hg j)
      _ = Fintype.card ι * B^i := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hm hp
  have hr : r = ∑ j, g j := by
    unfold r
    rw [sum_nat_mod]
    exact Nat.mod_eq_of_lt (hsum.trans_eq (pow_succ' B i).symm)
  rw [hr]
  refine ⟨hsum,?_⟩
  let s := univ.filter (fun j => e j = i)
  have htop : ∑ j ∈ s, g j = s.card * B^i := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j hj
    rw [show g j = (B^e j) % (B^(i+1)) from rfl,(mem_filter.mp hj).2,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hb (Nat.lt_succ_self _))]
  have hl : ∑ j ∈ univ \ s, g j < B^i := by
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    rw [sum_mul]
    calc
      _ ≤ ∑ _j ∈ univ \ s, B^i := by
        apply sum_le_sum
        intro j hj
        have hne : e j ≠ i := by simpa [s] using (mem_sdiff.mp hj).2
        rcases lt_or_gt_of_ne hne with h|h
        · exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans
            (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) h)
        simp [g,Nat.mod_eq_zero_of_dvd (pow_dvd_pow B h)]
      _ = (univ \ s).card * B^i := by simp
      _ < _ := by
        rw [mul_comm (B^i) B]
        exact Nat.mul_lt_mul_of_pos_right ((card_le_univ _).trans_lt
          (hm)) hp
  rw [← sum_sdiff (subset_univ s),htop,mul_comm s.card,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add]

def digit (p i : ℕ) := p % radix^(i+1) / radix^i
def test (p q : ℕ) : ℕ → Bool
 | 0 => true
 | i+1 => decide (digit q i ≤ digit p i) && test p q i
lemma at_digit {p q n : ℕ} (h : test p q n) (i : ℕ) (hi : i < n) :
    digit q i ≤ digit p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with a|a
    · exact a.symm ▸ h.1
    · exact ih h.2 a

def compareCode (a b : Code) (n : ℕ) : Bool :=
  decide (a.m < radix) && decide (b.m < radix) && decide (a.p < radix^n) &&
  decide (b.p < radix^n) && test a.p b.p n

lemma value {a b : Code} (n : ℕ) (h : compareCode a b n) {x : ℝ} (hx : 0 ≤ x) :
    b.v x ≤ a.v x := by
  classical
  have exp (c : Code) (m : c.m < radix) (p : c.p < radix^n) :
      c.v x = ∑ i ∈ range n, (digit c.p i : ℝ)*x^i := by
    obtain ⟨ι,I,e,hv,hp,hm⟩ := c.valid
    have he (t : ι) (_ : t ∈ univ) : e t ∈ range n := by
      have g : radix^e t ≤ c.p := hp ▸ single_le_sum (f:=fun i => radix^e i)
        (fun i _ => Nat.zero_le _) (mem_univ t)
      exact mem_range.mpr (lt_of_not_ge fun ge =>
        (g.trans_lt p).not_ge (Nat.pow_le_pow_right (by unfold radix; decide) ge))
    rw [hv,← sum_fiberwise_of_maps_to he]
    apply sum_congr rfl
    intro i _
    rw [hp,digit,(small_digits e (hm ▸ m) i).2,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  simp only [compareCode,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨am,bm⟩,ap⟩,bp⟩,ht⟩ := h
  rw [exp a am ap,exp b bm bp]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (at_digit ht i (mem_range.mp hi))) (pow_nonneg hx _)
end
end ClockCert

namespace ClockCert
noncomputable section
set_option maxHeartbeats 4000000

structure S where
  a : Code
  b : Code
  d : ℕ
  pos : 0 < d

def read (x : ℝ) (y : S) := (y.a.v x - y.b.v x) / (y.d : ℝ)
def num (p q : ℕ) [NeZero q] : S := ⟨const p,const 0,q,Nat.pos_of_ne_zero (NeZero.ne q)⟩
def arg : S := ⟨input,const 0,1,by decide⟩
instance (n : ℕ) : OfNat S n := ⟨num n 1⟩
instance : Add S where
  add u v :=
    let m := Nat.lcm u.d v.d
    let a := const (m/u.d)
    let b := const (m/v.d)
    ⟨a*u.a+b*v.a,a*u.b+b*v.b,m,Nat.lcm_pos u.pos v.pos⟩
instance : Neg S where
  neg u := ⟨u.b,u.a,u.d,u.pos⟩
instance : Sub S where
  sub u v := u + -v
instance : Mul S where
  mul u v := ⟨u.a*v.a+u.b*v.b,u.a*v.b+u.b*v.a,u.d*v.d,Nat.mul_pos u.pos v.pos⟩
def power (s : S) : ℕ → S
 | 0 => 1
 | n+1 => power s n * s
instance : Pow S ℕ := ⟨power⟩

@[simp] lemma read_num (x : ℝ) (p q : ℕ) [NeZero q] : read x (num p q) = (p:ℝ)/q := by
  simp [read,num,const]
@[simp] lemma read_nat (x : ℝ) (p : ℕ) : read x (ofNat(p) : S) = (p:ℝ) := by
  change read x (num p 1) = _
  simp
@[simp] lemma read_arg (x : ℝ) : read x arg = x := by simp [read,arg,const,input]
@[simp] lemma read_neg (x : ℝ) (u : S) : read x (-u) = -read x u := by
  change (u.b.v x-u.a.v x)/(u.d:ℝ) = _
  unfold read
  ring

lemma common (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (h : d ∣ m) (x : ℝ) :
    ((↑(m/d : ℕ):ℝ) * x) / m = x / d := by
  rw [div_eq_div_iff (by positivity) (by positivity),mul_right_comm _ x,← Nat.cast_mul,
    Nat.div_mul_cancel h,mul_comm]
@[simp] lemma read_add (x : ℝ) (u v : S) :
    read x (u+v) = read x u + read x v := by
  let m := Nat.lcm u.d v.d
  let a : ℝ := ↑(m/u.d : ℕ)
  let b : ℝ := ↑(m/v.d : ℕ)
  change (a*u.a.v x+b*v.a.v x-(a*u.b.v x+b*v.b.v x))/(m:ℝ) = _
  have hm := Nat.lcm_pos u.pos v.pos
  unfold read
  rw [← common u.d m u.pos hm (Nat.dvd_lcm_left _ _),
    ← common v.d m v.pos hm (Nat.dvd_lcm_right _ _)]
  unfold a b
  ring
@[simp] lemma read_sub (x : ℝ) (u v : S) :
    read x (u-v) = read x u - read x v := by
  change read x (u + -v) = _
  rw [read_add,read_neg,sub_eq_add_neg]
@[simp] lemma read_mul (x : ℝ) (u v : S) :
    read x (u*v) = read x u * read x v := by
  change (u.a.v x*v.a.v x+u.b.v x*v.b.v x-(u.a.v x*v.b.v x+u.b.v x*v.a.v x))/
    (↑(u.d*v.d):ℝ) = _
  rw [Nat.cast_mul]
  unfold read
  rw [div_mul_div_comm]
  congr 1
  ring
@[simp] lemma read_pow (x : ℝ) (u : S) (n : ℕ) : read x (u^n) = read x u ^ n := by
  induction n with
  | zero => change read x (1:S) = _; simp
  | succ n ih =>
    change read x (u^n*u) = _
    rw [read_mul,ih,pow_succ]
def testS (s : S) := compareCode s.a s.b 41
lemma pass {s : S} (h : testS s) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ read x s :=
  div_nonneg (sub_nonneg.mpr (value 41 h hx)) (Nat.cast_nonneg _)
end
end ClockCert

namespace ClockCert
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def kH := num 21 50
def kL := num 29 50
def kB := num 10003 20000
def kU := num 999 1000
def kV := num 461 1000
def kI := num 50 21

def X (b : Bool) : S := if b then 1+num 287 512 * arg else num 575 1024 * arg
def Y := 1+arg
def D (b : Bool) := (Y-X b)*(kU*Y-kV*X b)+kH*X b*Y
def N (b : Bool) := D b * Y
def T (b : Bool) := X b * Y^2
def tau (b : Bool) := kH * X b * (Y+num 15 100*kH*(Y-X b))
def intercept (b : Bool) := kU*Y^4-kV*kI^2*(tau b)^2
def priced (b : Bool) := intercept b+kB*(2*kV*kI^2*tau b*Y^2-(kU+kV)*kI*Y^4)

def A (b : Bool) (j : Fin 4) : S :=
  if j=0 then (if b then kL*N b else N b-kH*T b)
  else if j=1 then N b-kH*X b*D b
  else if j=2 then N b-kH^2*T b else N b
def M (b : Bool) (j : Fin 4) : S :=
  if j=0 then (if b then (X b*Y-D b)*Y else 0)
  else if j=1 then (Y^2-D b)*X b
  else if j=2 then kL*T b else T b
def E (b : Bool) (j : Fin 4) : S :=
  let t := N b
  let a := A b j
  let w := (t-a)*kI
  if j=3 then t^2 else if j=2 then kL*t^2
  else a*t-(t-w)*(kU*t-kV*w)
def R (b : Bool) (j : Fin 4) := if j=3 then kL*N b else A b j
def F (j : Fin 4) := if j=3 then num 50 29 else (1:S)

def prod (v : Fin 4 → S) := v 0*v 1*v 2*v 3
def price (v w : Fin 4 → S) :=
  prod (fun i => v i+w i) +
  2*(prod v + v 0*w 1*w 2*w 3 + w 0*v 1*w 2*w 3 +
    w 0*w 1*v 2*w 3 + w 0*w 1*w 2*v 3)

def loss (a t : S) :=
  let x := (t-a)*kI
  a^4*t^3-(num 293916543 50000000000*x^7 - num 40166469 1000000000*x^6*t +
    num 20186985777 250000000000*x^5*t^2 - num 21612213 1000000000*x^4*t^3 -
    num 1944769519 50000000000*x^3*t^4 + num 45939033 1000000000*x^2*t^5 -
    num 21021021021 50000000000*x*t^6 + num 62711768229 125000000000*t^7)

def total (b : Bool) (v : Fin 4 → Fin 4) :=
  let s := N b
  let t := T b
  let a := A b ∘ v
  let c := M b ∘ v
  let e := E b ∘ v
  let r := R b ∘ v
  let m := (r 0+r 1+r 2+r 3)*num 1 4
  let f := prod a*s^4-prod (F ∘ v)*loss m s*s
  let p := (price (fun _ => s*t) (fun i => c i*s) -
    price (fun i => a i*t) (fun i => c i*s))*num 1 12
  let ready := prod a*s^4-prod e
  intercept b*f*t^4 + priced b*p*s^4 - kB*Y^4*ready*t^4 - num 1 10000*Y^4*t^4*s^8

end
end ClockCert

namespace ClockCert
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
lemma finite_test (b : Bool) (i j k l : Fin 4) :
    testS (total b ![i,j,k,l]) = true := by
  revert b i j k l
  decide +kernel
lemma verified (b : Bool) (v : Fin 4 → Fin 4) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ read x (total b v) := by
  have e : ![v 0,v 1,v 2,v 3] = v := by ext i; fin_cases i <;> rfl
  have h := finite_test b (v 0) (v 1) (v 2) (v 3)
  rw [e] at h
  exact pass h hx
end
end ClockCert

open ClockQuad ClockBand ClockRace Finset
namespace ClockMean
noncomputable section
set_option maxHeartbeats 4000000

def den (r : ℝ) := shape r 1 + H*r
def startAt (z : ℝ) (b : Bool) := if b then 1-H/z else 0
def base (z c : ℝ) := 1-z+z*c
def off (z c : ℝ) := max c (C (base z c) 1)
def endpt (z r : ℝ) (b : Bool) (j : Fin 4) :=
  if j=0 then startAt z b else if j=1 then 1-den r else if j=2 then L else 1
def τ (r : ℝ) := H*r*(1+15/100*H*(1-r))
def I (r : ℝ) := 999/1000-461/1000*(50/21:ℝ)^2*τ r^2
def J (r : ℝ) := 2*(461/1000)*(50/21:ℝ)^2*τ r-(999/1000+461/1000)*(50/21:ℝ)
def price (x c : Profile) := (ClockPrefix.value 1 c - ClockPrefix.value x c)/12
def score (z r : ℝ) (c : Profile) :=
  let x := base z ∘ c
  I r * fee x c + (I r + β*J r)*price x c -
    β*((∏ i, x i) - ∏ i, off z (c i))

structure Param (z r : ℝ) (b : Bool) : Prop where
  zp : 0 < z
  zu : z ≤ 1
  rp : 0 < r
  ru : r ≤ 1
  eq : z*den r = H*r
  lo : b = true → H ≤ z
  hi : b = false → z ≤ H

lemma den_range {r : ℝ} (rp : 0 ≤ r) (ru : r ≤ 1) : H ≤ den r ∧ den r ≤ 1 := by
  unfold den H shape
  constructor <;> nlinarith [mul_nonneg rp (sub_nonneg.mpr ru),sq_nonneg (1-r)]

lemma param {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    ∃ r b, Param z r b := by
  let f := fun r : ℝ => H*r-z*den r
  have cf : Continuous f := by unfold f den shape; fun_prop
  have h0 : f 0 < 0 := by unfold f den shape H; linarith
  have h1 : 0 ≤ f 1 := by unfold f den shape H; linarith
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    cf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0.le,h1⟩)
  have rp := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have q := (sub_eq_zero.mp e).symm
  rcases le_total z H with h|h
  · exact ⟨r,false,hz,hu,rp,hr.2,q,by simp,fun _ => h⟩
  · exact ⟨r,true,hz,hu,rp,hr.2,q,fun _ => h,by simp⟩

variable {z r : ℝ} {b : Bool} (p : Param z r b)
include p

lemma kink : base z (1-den r) = 1-H*r := by
  unfold base
  linarith only [p.eq]
lemma equal : C (base z (1-den r)) 1 = 1-den r := by
  rw [kink p]
  unfold den C ClockMean.V H shape
  ring
lemma ends : 0 ≤ startAt z b ∧ startAt z b ≤ 1-den r ∧ 1-den r ≤ L ∧ L ≤ 1 := by
  obtain ⟨a,c⟩ := den_range p.rp.le p.ru
  refine ⟨?_,?_,by unfold H at a; unfold L; linarith,by norm_num [L]⟩
  · unfold startAt
    split
    · exact sub_nonneg.mpr ((div_le_one p.zp).mpr (p.lo ‹_›))
    · exact le_rfl
  · unfold startAt
    split
    · exact sub_le_sub_left ((le_div_iff₀ p.zp).mpr
        (by rw [mul_comm,p.eq]; have := p.ru; unfold H; linarith)) _
    · exact sub_nonneg.mpr c
lemma in_bounds {c : ℝ} (lo : startAt z b ≤ c) (hi : c ≤ 1) :
    L ≤ base z c ∧ base z c ≤ 1 ∧ c ≤ base z c := by
  unfold base
  refine ⟨?_,by nlinarith [p.zp],by nlinarith [p.zu]⟩
  have t := mul_le_mul_of_nonneg_left lo p.zp.le
  cases b
  · simp [startAt] at t
    have a := p.hi rfl
    unfold H at a
    unfold L
    linarith
  · simp only [startAt,if_true,mul_sub,mul_one,mul_div_cancel₀ _ p.zp.ne'] at t
    unfold L
    unfold H at t
    linarith

lemma active {c : ℝ} (lo : startAt z b ≤ c) (hi : c ≤ 1-den r) :
    off z c = C (base z c) 1 := by
  have u := (ends p).2.2.1.trans (ends p).2.2.2
  have m : base z c ≤ base z (1-den r) := by unfold base; gcongr; exact p.zp.le
  have a := (ClockRace.order _ _ (in_bounds p lo (hi.trans u)).1
    (in_bounds p (ends p).2.1 u).2.1 m).1
  change inactive _ ≤ inactive _ at a
  have eq (y) : inactive (ClockRace.norm y) = C y 1 := by
    unfold C ClockMean.V inactive
    rw [fact,mul_one]; rfl
  rw [eq,eq,equal p] at a
  exact max_eq_right (hi.trans a)
lemma dormant {c : ℝ} (lo : 1-den r ≤ c) (hi : c ≤ 1) :
    off z c = c := by
  have m : base z (1-den r) ≤ base z c := by unfold base; gcongr; exact p.zp.le
  have a := (ClockRace.order _ _ (in_bounds p (ends p).2.1 (lo.trans hi)).1
    (in_bounds p ((ends p).2.1.trans lo) hi).2.1 m).1
  have eq (y) : inactive (ClockRace.norm y) = C y 1 := by
    unfold C ClockMean.V inactive
    rw [fact,mul_one]; rfl
  rw [eq,eq,equal p] at a
  exact max_eq_left (a.trans lo)
lemma valid (j : Fin 4) : startAt z b ≤ endpt z r b j ∧ endpt z r b j ≤ 1 := by
  obtain ⟨_,h,k,l⟩ := ends p
  unfold endpt
  split_ifs <;> constructor <;> linarith
end
end ClockMean

open Finset ClockQuad ClockRace ClockMean
namespace ClockCert
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

variable {z r : ℝ} {b : Bool} (p : Param z r b)
include p
lemma arc : ∃ x : ℝ, 0 ≤ x ∧ read x (X b) = r * read x Y := by
  have e := p.eq
  have u := p.ru
  have rp := p.rp
  have h := den_range p.rp.le p.ru
  cases b
  · have t := mul_le_mul_of_nonneg_right (p.hi rfl) ((by norm_num [H] : 0 ≤ H).trans h.1)
    have a : r < 575/1024 := by
      rw [e] at t
      unfold den shape H at t
      by_contra! g
      nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr u)]
    refine ⟨r/(575/1024-r),div_nonneg rp.le (by linarith),?_⟩
    have hne : 575-1024*r ≠ 0 := by linarith
    have hne2 : 575/1024-r ≠ 0 := by linarith
    norm_num [X,Y]
    field_simp
    <;> ring
  · have t := mul_le_mul_of_nonneg_right (p.lo rfl) ((by norm_num [H] : 0 ≤ H).trans h.1)
    have a : 287/512 < r := by
      rw [e] at t
      unfold den shape H at t
      by_contra! g
      nlinarith [sq_nonneg r]
    refine ⟨(1-r)/(r-287/512),div_nonneg (by linarith) (by linarith),?_⟩
    have hne : r*512-287 ≠ 0 := by linarith
    have hne2 : r-287/512 ≠ 0 := by linarith
    simp only [X,Y,if_true,read_add,read_mul,read_arg,read_num,read_nat]
    push_cast
    linarith only [div_mul_cancel₀ (1-r) hne2]

structure Point (z r : ℝ) (b : Bool) (x : ℝ) extends Param z r b where
  xp : 0 ≤ x
  coord : read x (X b) = r * read x Y

omit p
variable {x : ℝ} (q : Point z r b x)
include q

lemma yp : 0 < read x Y := by simpa [Y] using add_pos_of_pos_of_nonneg zero_lt_one q.xp
lemma dp : read x (D b) = den r * (read x Y)^2 := by
  simp only [D,read_add,read_mul,read_sub,q.coord,kU,kV,kH,read_num]
  unfold den shape H
  push_cast
  ring
lemma np : 0 < read x (N b) := by
  rw [N,read_mul,dp q]
  have a := yp q
  have d := lt_of_lt_of_le (by norm_num [H] : 0 < H) (den_range q.rp.le q.ru).1
  positivity
lemma tp : 0 < read x (T b) := by
  rw [T,read_mul,read_pow,q.coord]
  have a := yp q
  have d := q.rp
  positivity
lemma tzn : H * read x (T b) = z * read x (N b) := by
  rw [T,N,read_mul,read_mul,read_pow,q.coord,dp q]
  linear_combination -(read x Y)^3 * q.eq
lemma int_eq : read x (intercept b) = I r*(read x Y)^4 := by
  simp only [intercept,tau,kU,kV,kI,kH,read_mul,read_add,read_pow,read_num,read_sub,q.coord]
  unfold I τ H
  push_cast
  ring
lemma pr_eq : read x (priced b) = (I r+β*J r)*(read x Y)^4 := by
  simp only [priced,int_eq q,tau,kB,kU,kV,kI,kH,read_mul,read_add,read_pow,read_num,read_sub,read_nat,q.coord]
  unfold J τ H β
  push_cast
  ring

lemma act_eq (j : Fin 4) :
    read x (A b j) = base z (endpt z r b j)*read x (N b) := by
  have k := tzn q
  have w := kink q.toParam
  unfold A endpt
  split_ifs with e f g
  · simp only [read_mul,kL,read_num,base,startAt,f,if_true,mul_sub,mul_one,
      mul_div_cancel₀ _ q.zp.ne']
    unfold H
    push_cast
    ring
  · simp only [read_sub,read_mul,kH,read_num,base,startAt,if_neg f]
    unfold H at k
    push_cast
    linarith only [k]
  · rw [w,N]
    simp only [read_sub,read_mul,kH,read_num,q.coord]
    unfold H
    push_cast
    ring
  · simp only [read_sub,read_mul,read_pow,kH,kL,read_num,base,L]
    unfold H at k
    push_cast
    linarith only [k]
  · unfold base
    ring

lemma mark_eq (j : Fin 4) :
    read x (M b j) = endpt z r b j *read x (T b) := by
  unfold M endpt
  split_ifs with h f
  · simp only [read_mul,read_sub,startAt,f,if_true]
    have a : H/z*read x (T b)=read x (D b)*read x Y := by
      rw [div_mul_eq_mul_div,div_eq_iff q.zp.ne']
      simpa only [N,read_mul,mul_comm z] using tzn q
    rw [f] at a
    rw [sub_mul 1,one_mul,a,T,read_mul,read_pow]
    ring
  · simp [startAt,f]
  · simp only [T,read_mul,read_pow,read_sub,dp q]
    ring
  · norm_num [kL,L]
  · ring

lemma inactive_eq (j : Fin 4) :
    read x (E b j) = off z (endpt z r b j)*read x (N b)^2 := by
  have h := ends q.toParam
  have lowcase (w : ℝ) (lo : startAt z b ≤ w) (hi : w ≤ 1-den r) :
      base z w * read x (N b)*read x (N b) -
      (read x (N b)-(read x (N b)-base z w*read x (N b))*(50/21)) *
      (999/1000*read x (N b)-461/1000*((read x (N b)-base z w*read x (N b))*(50/21))) =
      off z w*read x (N b)^2 := by
    rw [active q.toParam lo hi]
    unfold C ClockMean.V H shape
    ring
  fin_cases j
  · simp [E,act_eq q,kU,kV,kI,endpt]
    exact lowcase _ le_rfl h.2.1
  · simp [E,act_eq q,kU,kV,kI,endpt]
    exact lowcase _ h.2.1 le_rfl
  · simp [E,endpt,dormant q.toParam h.2.2.1 h.2.2.2,kL]
    norm_num [L]
  · simp [E,endpt,dormant q.toParam (h.2.2.1.trans h.2.2.2) le_rfl]
end
end ClockCert

open Finset ClockQuad ClockRace ClockMean
namespace ClockCert
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

lemma sc_lo {c : ℝ} (h : c ≤ L) : sc c = 1 :=
  max_eq_left ((div_le_one (by norm_num [L] : 0 < L)).mpr h)
lemma sc_hi {c : ℝ} (h : L ≤ c) : sc c = c/L :=
  max_eq_right ((one_le_div (by norm_num [L] : 0 < L)).mpr h)
variable {x z r : ℝ} {b : Bool} (q : Point z r b x)
include q
lemma feq (j : Fin 4) : read x (F j) = sc (endpt z r b j) := by
  have h := ends q.toParam
  fin_cases j <;> simp [F,endpt]
  · exact (sc_lo (h.2.1.trans h.2.2.1)).symm
  · exact (sc_lo h.2.2.1).symm
  · exact (sc_lo le_rfl).symm
  · rw [sc_hi h.2.2.2]
    norm_num [L]

lemma req (j : Fin 4) : read x (R b j) =
    (base z (endpt z r b j) / sc (endpt z r b j))*read x (N b) := by
  have h := ends q.toParam
  unfold R
  split
  · simp [endpt,‹j=3›,sc_hi h.2.2.2,kL,base]
    norm_num [L]
  · have a : endpt z r b j ≤ L := by
      unfold endpt
      split_ifs <;> first | exact h.2.1.trans h.2.2.1 | exact h.2.2.1 | exact le_rfl |
        (exfalso; revert ‹j ≠ 3›; omega)
    rw [act_eq q,sc_lo a,div_one]

omit q
lemma loss_read (a t : S) :
    read x (loss a t) = ClockMean.R (read x a) (read x t) := by
  simp only [loss,read_sub,read_mul,read_pow,read_add,read_num,kI]
  unfold ClockMean.R H ClockQuad.tail
  push_cast
  ring

lemma loss_scale (a t : ℝ) : ClockMean.R (a*t) t = ClockMean.R a 1*t^7 := by
  unfold ClockMean.R H ClockQuad.tail
  ring

lemma prod_read (v : Fin 4 → S) (a : Profile) (s : ℝ)
    (e : ∀ i, read x (v i) = a i*s) :
    read x (prod v) = (∏ i, a i)*s^4 := by
  simp only [prod,read_mul,e,four]
  ring

lemma price_read (v w : Fin 4 → S) (a c : Profile) (s : ℝ)
    (e : ∀ i, read x (v i) = a i*s) (f : ∀ i, read x (w i) = c i*s) :
    read x (price v w) = ClockPrefix.value a c*s^4 := by
  simp only [price,prod,read_mul,read_add,read_nat,e,f,ClockPrefix.value]
  push_cast
  ring

include q
lemma substitute (v : Fin 4 → Fin 4) :
    read x (total b v) =
      (score z r (endpt z r b ∘ v)-1/10000)*(read x Y)^4*(read x (T b))^4*(read x (N b))^8 := by
  let s := read x (N b)
  let t := read x (T b)
  let c := endpt z r b ∘ v
  let a := base z ∘ c
  let w := res c a
  have t0 (i : Fin 4) : read x (M b (v i)*N b) = c i*(s*t) := by
    rw [read_mul,mark_eq q]; unfold c s t; simp [mul_assoc,mul_comm,mul_left_comm]
  have t1 (i : Fin 4) : read x (A b (v i)*T b) = a i*(s*t) := by
    rw [read_mul,act_eq q,mul_assoc]; rfl
  have p1 := price_read (x:=x) (fun _ => N b*T b) (fun i => (M b ∘ v) i*N b) 1 c (s*t)
    (fun i => by simp [s,t]) t0
  have p2 := price_read (x:=x) (fun i => (A b ∘ v) i*T b) (fun i => (M b ∘ v) i*N b) a c (s*t) t1 t0
  have pa := prod_read (A b ∘ v) a s (fun i => act_eq q (v i))
  have pe := prod_read (E b ∘ v) (off z ∘ c) (s^2) (fun i => inactive_eq q (v i))
  have pf := prod_read (x:=x) (F ∘ v) (sc ∘ c) 1 (fun i => by rw [mul_one]; exact feq q (v i))
  have pr : read x (((R b ∘ v) 0+(R b ∘ v) 1+(R b ∘ v) 2+(R b ∘ v) 3)*num 1 4) = avg w*s := by
    simp only [Function.comp_apply,read_mul,read_num,read_add,req q,av,w,res,a,c,s]
    push_cast
    ring
  unfold total
  simp only [read_sub,read_add,read_mul,read_pow,read_num,int_eq q,pr_eq q,kB,
    pa,pe,pf,p1,p2,loss_read,pr,loss_scale,one_pow,mul_one]
  dsimp only [s]
  rw [loss_scale]
  change _ = (I r*fee a c+(I r+β*J r)*ClockMean.price a c-
    β*((∏ i, a i)-∏ i, (off z ∘ c) i)-1/10000)*(read x Y)^4*t^4*s^8
  unfold fee ClockMean.price β
  push_cast
  dsimp only [w,t,s,Function.comp_apply]
  ring

end
end ClockCert

open ClockMean

theorem condorcet_clock_endpoint_prices {z r : ℝ} {b : Bool} (p : Param z r b)
    (v : Fin 4 → Fin 4) : 1/10000 ≤ score z r (endpt z r b ∘ v) := by
  obtain ⟨x,xp,xe⟩ := ClockCert.arc p
  have q : ClockCert.Point z r b x := ⟨p,xp,xe⟩
  have t := ClockCert.verified b v xp
  rw [ClockCert.substitute q] at t
  have a := ClockCert.np q
  have c := ClockCert.tp q
  have d := ClockCert.yp q
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left t (pow_pos a 8)) (pow_pos c 4)) (pow_pos d 4)
