import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelFourTeamExceptionCoreProperty
import AFTD.Kb.Tcs.PinwheelLargeSecondPeriodFirstFold
import AFTD.Kb.Tcs.PinwheelTwoThreeFiveFirstFold
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G

/-!
# pinwheel_four_team_fold_exception_has_three_five_core

Topic: algorithms   Node: acc0c9e6a81b

Provenance: helper lemma. Candidate and negation for OP-2742; experiments 48328, 48330, 48333, 48336.

Every four-team target-density instance whose four rounded folds all miss the available lower-arity density guarantees has the period-3/period-5 core.
-/

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
section
set_option autoImplicit false
namespace FourCalendar2742
structure Team where
  p : ℕ
  x : ℕ
deriving DecidableEq, Repr
structure Fr where
  n : ℕ
  d : ℕ
deriving DecidableEq, Repr

def lo : Fr := ⟨13,12⟩
def target : Fr := ⟨139,120⟩
def unit : Fr := ⟨1,1⟩
def plus (a b : Fr) : Fr := ⟨a.n*b.d+b.n*a.d,a.d*b.d⟩
def times (a b : Fr) : Fr := ⟨a.n*b.n,a.d*b.d⟩
def less (a b : Fr) := decide (a.n*b.d<b.n*a.d)
def rate (a : Team) : Fr := ⟨a.x,a.p⟩
def fold (a b : Team) : ℕ := (b.p*(a.p-a.x)+a.p-1)/a.p
def after (a b : Team) : Fr := ⟨b.x,fold a b⟩
def gain (a : Team) (m : ℕ) : Fr := ⟨(a.p-a.x)*m+a.p,a.p*m⟩
def pairRate (a b : Team) := plus (rate a) (rate b)
def tripleRate (a b c : Team) := plus (pairRate a b) (rate c)
def fullRate (a b c d : Team) := plus (tripleRate a b c) (rate d)

def gap (raw fixed K : Fr) := less (plus target (times K fixed)) (plus raw (times K lo))
def twoTest (a b : Team) (m : ℕ) :=
  gap (pairRate a b) (after a b) (gain a m) && gap (pairRate a b) (after b a) (gain b m)
def threeTest (a b c : Team) (m : ℕ) :=
  gap (tripleRate a b c) (plus (after a b) (after a c)) (gain a m) &&
  gap (tripleRate a b c) (plus (after b a) (after b c)) (gain b m) &&
  gap (tripleRate a b c) (plus (after c a) (after c b)) (gain c m)
def cut (i a b c : Team) :=
  if fold i a=fold i b ∨ fold i a=fold i c ∨ fold i b=fold i c then unit else lo
def fail (i a b c : Team) :=
  less (plus (plus (after i a) (after i b)) (after i c)) (cut i a b c)
def allFail (a b c d : Team) := fail a b c d && fail b a c d && fail c a b d && fail d a b c
def core (a b : Team) := a==⟨3,1⟩ && b==⟨5,3⟩
def special (a b c : Team) := a==⟨2,1⟩ && b==⟨3,1⟩ && c==⟨5,1⟩

/-- At most 42 possible last periods remain unless the (2,3,5) lemma applies. -/
def leaf (a b c : Team) (p : ℕ) := if c.p<p && threeTest a b c p then
    (List.range p).all fun x => !(0<x && !less (fullRate a b c ⟨p,x⟩) target && allFail a b c ⟨p,x⟩)
  else true
def third (a b c : Team) :=
  if 0<c.x && less (tripleRate a b c) lo && threeTest a b c (c.p+1) then
    special a b c || (!threeTest a b c 43 && (List.range 43).all (leaf a b c))
  else true
def extend (a b : Team) (c : ℕ) :=
  if b.p<c && twoTest a b c then (List.range c).all (fun z => third a b ⟨c,z⟩) else true
def pairCheck (a b : Team) :=
  if 2≤a.p && a.p<b.p && 0<a.x && 0<b.x && !core a b && less (pairRate a b) lo &&
      twoTest a b (b.p+1) then
    !twoTest a b 121 && (List.range 121).all (extend a b)
  else true
def firstCheck (p : ℕ) := (List.range 15).all fun b =>
  (List.range p).all fun x => (List.range b).all fun y => pairCheck ⟨p,x⟩ ⟨b,y⟩

end FourCalendar2742
end

section
namespace FourCalendar2742
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
theorem first0 : firstCheck 0=true := by decide +kernel
theorem first1 : firstCheck 1=true := by decide +kernel
end FourCalendar2742
end

section
namespace FourCalendar2742
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
theorem first2 : firstCheck 2=true := by decide +kernel
end FourCalendar2742
end

section
namespace FourCalendar2742
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
theorem first3 : firstCheck 3=true := by decide +kernel
end FourCalendar2742
end

section
namespace FourCalendar2742
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
theorem first4 : firstCheck 4=true := by decide +kernel
end FourCalendar2742
end

section
namespace FourCalendar2742
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
theorem first5 : firstCheck 5=true := by decide +kernel
theorem first6 : firstCheck 6=true := by decide +kernel
theorem first7 : firstCheck 7=true := by decide +kernel
end FourCalendar2742
end

section
namespace FourCalendar2742
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
theorem first8 : firstCheck 8=true := by decide +kernel
theorem first9 : firstCheck 9=true := by decide +kernel
theorem first10 : firstCheck 10=true := by decide +kernel
theorem first11 : firstCheck 11=true := by decide +kernel
theorem first12 : firstCheck 12=true := by decide +kernel
theorem first13 : firstCheck 13=true := by decide +kernel
theorem first14 : firstCheck 14=true := by decide +kernel
end FourCalendar2742
end

section
namespace FourCalendar2742
theorem all_checked : ∀ n, n<15 → firstCheck n=true := by
  intro n
  match n with
  | 0 => exact fun _ => first0
  | 1 => exact fun _ => first1
  | 2 => exact fun _ => first2
  | 3 => exact fun _ => first3
  | 4 => exact fun _ => first4
  | 5 => exact fun _ => first5
  | 6 => exact fun _ => first6
  | 7 => exact fun _ => first7
  | 8 => exact fun _ => first8
  | 9 => exact fun _ => first9
  | 10 => exact fun _ => first10
  | 11 => exact fun _ => first11
  | 12 => exact fun _ => first12
  | 13 => exact fun _ => first13
  | 14 => exact fun _ => first14
  | k+15 => intro small; omega
end FourCalendar2742
end

section

set_option autoImplicit false
namespace FourCalendar2742

noncomputable def val (b : Fr) : ℝ := (b.n:ℝ)/b.d
abbrev Pos (b : Fr) := 0 < b.d
def Good (a : Team) := 0 < a.p ∧ a.x < a.p
theorem plus_pos {a b : Fr} (x : Pos a) (y : Pos b) : Pos (plus a b) := Nat.mul_pos x y
theorem times_pos {a b : Fr} (x : Pos a) (y : Pos b) : Pos (times a b) := Nat.mul_pos x y
theorem plus_val {a b : Fr} (x : Pos a) (y : Pos b) : val (plus a b)=val a+val b := by
  have h : (a.d:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt x
  have k : (b.d:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt y
  simp only [val,plus,Nat.cast_add,Nat.cast_mul]
  field_simp <;> ring
theorem times_val {a b : Fr} : val (times a b)=val a*val b := by
  simp only [val,times,Nat.cast_mul,div_mul_div_comm]
theorem less_iff {a b : Fr} (x : Pos a) (y : Pos b) : less a b=true ↔ val a < val b := by
  have h : (0:ℝ) < a.d := by exact_mod_cast x
  have k : (0:ℝ) < b.d := by exact_mod_cast y
  rw [val,val,div_lt_div_iff₀ h k]
  simp only [less,decide_eq_true_eq]; exact_mod_cast Iff.rfl
theorem gap_iff {a b k : Fr} (pa : Pos a) (pb : Pos b) (pk : Pos k) :
    gap a b k=true ↔ 139/120 + val k * val b < val a + val k * (13/12) := by
  change less _ _=true ↔ _
  rw [less_iff (plus_pos (a:=target) (by decide) (times_pos pk pb))
    (plus_pos pa (times_pos pk (b:=lo) (by decide))),
    plus_val (a:=target) (by decide) (times_pos pk pb),plus_val pa (times_pos pk (b:=lo) (by decide)),
    times_val,times_val]
  norm_num [val,target,lo]
theorem after_pos {a b : Team} (ga : Good a) (gb : Good b) : Pos (after a b) :=
  PinwheelFirstFold.qpos ga.1 ga.2 gb.1
theorem rate_pos {a : Team} (ga : Good a) : Pos (rate a) := ga.1
theorem gain_pos {a : Team} {m : ℕ} (ga : Good a) (hm : 0 < m) : Pos (gain a m) := Nat.mul_pos ga.1 hm
theorem gain_val {a : Team} {m : ℕ} (ga : Good a) (hm : 0 < m) :
    val (gain a m)=1-val (rate a)+1/(m:ℝ) := by
  have ap : (a.p:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt ga.1
  have mp : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  simp only [val,gain,rate,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ga.2.le]
  field_simp <;> ring
theorem gain_positive {a : Team} {m : ℕ} (ga : Good a) (hm : 0 < m) : 0 < val (gain a m) := by
  have pos : 0 < (gain a m).n := Nat.add_pos_right _ ga.1
  exact div_pos (by exact_mod_cast pos) (by exact_mod_cast gain_pos ga hm)
theorem weighted {i t : Team} {m : ℕ} (gi : Good i) (gt : Good t) (hm : 0 < m) (bound : m≤t.p) :
    val (rate t) ≤ val (gain i m) * val (after i t) := by
  rw [gain_val gi hm]
  exact PinwheelFirstFold.weighted (v:=t.x) gi.1 gi.2 hm bound
theorem no_expansion {i t : Team} (gi : Good i) (gt : Good t) : val (rate t)≤val (after i t) := by
  have smaller : fold i t≤t.p := by
    change (t.p * (i.p-i.x) + i.p-1)/i.p ≤ t.p
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul gi.1).mpr
    have h := Nat.mul_le_mul_left t.p (Nat.sub_le i.p i.x)
    have := gi.1; rw [Nat.succ_mul]; omega
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast after_pos gi gt) (by exact_mod_cast smaller)
end FourCalendar2742
end

section
set_option autoImplicit false
namespace FourCalendar2742

theorem three_card (x y z : ℕ) : ({x,y,z}:Finset ℕ).card≤2 ↔ x=y ∨ x=z ∨ y=z := by
  by_cases xy : x=y <;> by_cases xz : x=z <;> by_cases yz : y=z <;>
    simp_all [Finset.card_insert_of_notMem]

theorem fail_iff (i a b c : Team) (gi : Good i) (ga : Good a) (gb : Good b) (gc : Good c) :
    fail i a b c=true ↔ val (after i a)+val (after i b)+val (after i c) <
      if ({fold i a,fold i b,fold i c}:Finset ℕ).card≤2 then (1:ℝ) else 13/12 := by
  have pc : Pos (cut i a b c) := by unfold cut; split <;> decide
  change less _ _=true ↔ _
  rw [less_iff (plus_pos (plus_pos (after_pos gi ga) (after_pos gi gb)) (after_pos gi gc)) pc,
    plus_val (plus_pos (after_pos gi ga) (after_pos gi gb)) (after_pos gi gc),
    plus_val (after_pos gi ga) (after_pos gi gb)]
  by_cases eq : fold i a=fold i b ∨ fold i a=fold i c ∨ fold i b=fold i c
  · have hc := (three_card _ _ _).mpr eq
    simp [cut,eq,hc,unit,val]
  · have hc := mt (three_card _ _ _).mp eq
    norm_num [cut,eq,hc,lo,val]

theorem weak_fail (i a b c : Team) (gi : Good i) (ga : Good a) (gb : Good b) (gc : Good c)
    (hf : fail i a b c=true) : val (after i a)+val (after i b)+val (after i c) < 13/12 := by
  have h := (fail_iff i a b c gi ga gb gc).mp hf
  split at h <;> linarith

structure Facts (a b c d : Team) : Prop where
  ga : Good a
  gb : Good b
  gc : Good c
  gd : Good d
  two : 2≤a.p
  ab : a.p < b.p
  bc : b.p < c.p
  cd : c.p < d.p
  xa : 0 < a.x
  xb : 0 < b.x
  xc : 0 < c.x
  xd : 0 < d.x
  lower : (139:ℝ)/120 ≤ val (rate a)+val (rate b)+val (rate c)+val (rate d)
  f0 : fail a b c d=true
  f1 : fail b a c d=true
  f2 : fail c a b d=true
  f3 : fail d a b c=true

variable {a b c d : Team}
theorem rate_nonneg (i : Team) : 0≤val (rate i) := by unfold val rate; positivity
theorem total_pair (F : Facts a b c d) : less (pairRate a b) lo=true := by
  apply (less_iff (plus_pos (rate_pos F.ga) (rate_pos F.gb)) (by decide)).mpr
  rw [plus_val (rate_pos F.ga) (rate_pos F.gb)]
  change _ < (13:ℝ)/12
  linarith [weak_fail d a b c F.gd F.ga F.gb F.gc F.f3,no_expansion F.gd F.ga,no_expansion F.gd F.gb,
    no_expansion F.gd F.gc,rate_nonneg c]
theorem total_three (F : Facts a b c d) : less (tripleRate a b c) lo=true := by
  apply (less_iff (plus_pos (plus_pos (rate_pos F.ga) (rate_pos F.gb)) (rate_pos F.gc)) (by decide)).mpr
  change val (plus (plus (rate a) (rate b)) (rate c)) < (13:ℝ)/12
  rw [plus_val (plus_pos (rate_pos F.ga) (rate_pos F.gb)) (rate_pos F.gc),plus_val (rate_pos F.ga) (rate_pos F.gb)]
  linarith [weak_fail d a b c F.gd F.ga F.gb F.gc F.f3,no_expansion F.gd F.ga,no_expansion F.gd F.gb,no_expansion F.gd F.gc]
theorem total_full (F : Facts a b c d) : less (fullRate a b c d) target=false := by
  apply Bool.eq_false_iff.mpr; intro bad
  have z := (less_iff (plus_pos (plus_pos (plus_pos (rate_pos F.ga) (rate_pos F.gb)) (rate_pos F.gc)) (rate_pos F.gd)) (b:=target) (by decide)).mp bad
  change val (plus (plus (plus (rate a) (rate b)) (rate c)) (rate d)) < (139:ℝ)/120 at z
  rw [plus_val (plus_pos (plus_pos (rate_pos F.ga) (rate_pos F.gb)) (rate_pos F.gc)) (rate_pos F.gd),
    plus_val (plus_pos (rate_pos F.ga) (rate_pos F.gb)) (rate_pos F.gc),plus_val (rate_pos F.ga) (rate_pos F.gb)] at z
  exact (not_lt_of_ge F.lower) z

theorem two_gap (i j k l : Team) {raw : Fr} {m : ℕ} (hm : 0 < m) (mk : m≤k.p) (ml : m≤l.p)
    (gi : Good i) (gj : Good j) (gk : Good k) (gl : Good l) (pos : Pos raw)
    (tot : (139:ℝ)/120≤val raw+val (rate k)+val (rate l))
    (hf : fail i j k l=true) : gap raw (after i j) (gain i m)=true := by
  apply (gap_iff pos (after_pos gi gj) (gain_pos gi hm)).mpr
  have h := mul_lt_mul_of_pos_left (weak_fail i j k l gi gj gk gl hf) (gain_positive gi hm)
  nlinarith only [h,tot,weighted gi gk hm mk,weighted gi gl hm ml]
theorem three_gap (i j k l : Team) {raw : Fr} {m : ℕ} (hm : 0 < m) (ml : m≤l.p)
    (gi : Good i) (gj : Good j) (gk : Good k) (gl : Good l) (pos : Pos raw)
    (tot : (139:ℝ)/120≤val raw+val (rate l))
    (hf : fail i j k l=true) : gap raw (plus (after i j) (after i k)) (gain i m)=true := by
  apply (gap_iff pos (plus_pos (after_pos gi gj) (after_pos gi gk)) (gain_pos gi hm)).mpr
  rw [plus_val (after_pos gi gj) (after_pos gi gk)]
  have h := mul_lt_mul_of_pos_left (weak_fail i j k l gi gj gk gl hf) (gain_positive gi hm)
  nlinarith only [h,tot,weighted gi gl hm ml]
theorem need_two (F : Facts a b c d) {m : ℕ} (hm : 0 < m) (mc : m≤c.p) : twoTest a b m=true := by
  have pp := plus_pos (rate_pos F.ga) (rate_pos F.gb)
  have t : (139:ℝ)/120≤val (pairRate a b)+val (rate c)+val (rate d) := by
    simpa only [pairRate,plus_val (rate_pos F.ga) (rate_pos F.gb)] using F.lower
  exact Bool.and_eq_true_iff.mpr ⟨two_gap a b c d hm mc (mc.trans F.cd.le) F.ga F.gb F.gc F.gd pp t F.f0,
    two_gap b a c d hm mc (mc.trans F.cd.le) F.gb F.ga F.gc F.gd pp t F.f1⟩
theorem need_three (F : Facts a b c d) {m : ℕ} (hm : 0 < m) (md : m≤d.p) : threeTest a b c m=true := by
  have pp := plus_pos (rate_pos F.ga) (rate_pos F.gb)
  have tt := plus_pos pp (rate_pos F.gc)
  have t : (139:ℝ)/120≤val (tripleRate a b c)+val (rate d) := by
    simpa only [tripleRate,pairRate,plus_val pp (rate_pos F.gc),plus_val (rate_pos F.ga) (rate_pos F.gb)] using F.lower
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨three_gap a b c d hm md F.ga F.gb F.gc F.gd tt t F.f0,
     three_gap b a c d hm md F.gb F.ga F.gc F.gd tt t F.f1⟩,
    three_gap c a b d hm md F.gc F.ga F.gb F.gd tt t F.f2⟩
theorem second_bound (F : Facts a b c d) : b.p < 15 := by
  by_contra! big
  have h := pinwheel_large_second_period_first_fold _ _ _ _ _ _ _ _ F.ga.1 F.ga.2 F.ab F.bc.le F.cd.le big F.lower
  exact (not_lt_of_ge h) (weak_fail a b c d F.ga F.gb F.gc F.gd F.f0)
theorem not_special (F : Facts a b c d) : special a b c=false := by
  apply Bool.eq_false_iff.mpr; intro sp
  obtain ⟨⟨ea,eb⟩,ec⟩ : (a=⟨2,1⟩ ∧ b=⟨3,1⟩) ∧ c=⟨5,1⟩ := by simpa [special] using sp
  subst a; subst b; subst c
  have h := pinwheel_two_three_five_first_fold d.p d.x F.cd F.xd (by simpa [val,rate] using F.lower)
  have upper := weak_fail _ _ _ _ F.ga F.gb F.gc F.gd F.f0
  norm_num [val,after,fold,pinwheel_team_fold_period] at upper
  have eq : d.p+2-1=d.p+1 := by omega
  try rw [eq] at upper
  linarith
end FourCalendar2742
end

section

set_option autoImplicit false
namespace FourCalendar2742
variable {a b c d : Team}

theorem classify (checks : ∀n,n < 15 → firstCheck n=true) (F : Facts a b c d) : core a b=true := by
  cases e : core a b
  case true => rfl
  case false =>
    have small := second_bound F
    have t := checks a.p (F.ab.trans small)
    have ub := List.all_eq_true.mp t b.p (List.mem_range.mpr small)
    have ux := List.all_eq_true.mp ub a.x (List.mem_range.mpr F.ga.2)
    have p : pairCheck a b=true := List.all_eq_true.mp ux b.x (List.mem_range.mpr F.gb.2)
    have start := need_two F (Nat.zero_lt_succ b.p) F.bc
    simp only [pairCheck,F.two,F.ab,F.xa,F.xb,decide_true,e,Bool.not_false,total_pair F,start,Bool.true_and,if_true] at p
    obtain ⟨outside,pool⟩ := Bool.and_eq_true_iff.mp p
    have bound : c.p < 121 := by
      by_contra! long
      have ok := need_two F (m:=121) (by decide) long
      simp [ok] at outside
    have pp := List.all_eq_true.mp pool c.p (List.mem_range.mpr bound)
    simp only [extend,F.bc,decide_true,need_two F F.gc.1 (le_refl c.p),Bool.true_and,if_true] at pp
    have branch : third a b c=true := List.all_eq_true.mp pp c.x (List.mem_range.mpr F.gc.2)
    have enter := need_three F (Nat.zero_lt_succ c.p) F.cd
    simp only [third,F.xc,decide_true,total_three F,enter,Bool.true_and,if_true,not_special F,Bool.false_or] at branch
    obtain ⟨outside,ds⟩ := Bool.and_eq_true_iff.mp branch
    have dbound : d.p < 43 := by
      by_contra! long
      have ok := need_three F (m:=43) (by decide) long
      simp [ok] at outside
    have endtest := List.all_eq_true.mp ds d.p (List.mem_range.mpr dbound)
    simp only [leaf,F.cd,decide_true,need_three F F.gd.1 (le_refl d.p),Bool.true_and,if_true] at endtest
    have final := List.all_eq_true.mp endtest d.x (List.mem_range.mpr F.gd.2)
    change (!(decide (0 < d.x) && !(less (fullRate a b c d) target) && allFail a b c d))=true at final
    simp [F.xd,total_full F,allFail,F.f0,F.f1,F.f2,F.f3] at final

theorem source (checks : ∀n,n < 15 → firstCheck n=true) : pinwheel_four_team_exception_core_property := by
  intro p x mono two pos density failed
  let A : Fin 4 → Team := fun i => ⟨p i,x i⟩
  have g (i : Fin 4) : Good (A i) := ⟨(Nat.zero_lt_two.trans_le (two i)),(pos i).2⟩
  have erase0 : (Finset.univ.erase (0:Fin 4))={1,2,3} := by decide
  have erase1 : (Finset.univ.erase (1:Fin 4))={0,2,3} := by decide
  have erase2 : (Finset.univ.erase (2:Fin 4))={0,1,3} := by decide
  have erase3 : (Finset.univ.erase (3:Fin 4))={0,1,2} := by decide
  have facts : Facts (A 0) (A 1) (A 2) (A 3) := by
    refine ⟨g 0,g 1,g 2,g 3,two 0,mono (by decide : (0:Fin 4) < 1),mono (by decide : (1:Fin 4) < 2),
      mono (by decide : (2:Fin 4) < 3),(pos 0).1,(pos 1).1,(pos 2).1,(pos 3).1,?_,?_,?_,?_,?_⟩
    · simpa [Fin.sum_univ_four,A,val,rate,add_assoc] using density
    · apply (fail_iff _ _ _ _ (g 0) (g 1) (g 2) (g 3)).mpr
      have localFail := failed 0
      simp [erase0,A,val,after,fold,pinwheel_team_fold_period,add_assoc,Finset.sum_insert] at localFail ⊢
      convert localFail using 2 <;> congr! <;> first | rfl | exact Subsingleton.elim ..
    · apply (fail_iff _ _ _ _ (g 1) (g 0) (g 2) (g 3)).mpr
      have localFail := failed 1
      simp [erase1,A,val,after,fold,pinwheel_team_fold_period,add_assoc,Finset.sum_insert] at localFail ⊢
      convert localFail using 2 <;> congr! <;> first | rfl | exact Subsingleton.elim ..
    · apply (fail_iff _ _ _ _ (g 2) (g 0) (g 1) (g 3)).mpr
      have localFail := failed 2
      simp [erase2,A,val,after,fold,pinwheel_team_fold_period,add_assoc,Finset.sum_insert] at localFail ⊢
      convert localFail using 2 <;> congr! <;> first | rfl | exact Subsingleton.elim ..
    · apply (fail_iff _ _ _ _ (g 3) (g 0) (g 1) (g 2)).mpr
      have localFail := failed 3
      simp [erase3,A,val,after,fold,pinwheel_team_fold_period,add_assoc,Finset.sum_insert] at localFail ⊢
      convert localFail using 2 <;> congr! <;> first | rfl | exact Subsingleton.elim ..
  have result := classify checks facts
  have eq : A 0=⟨3,1⟩ ∧ A 1=⟨5,3⟩ := by simpa [core] using result
  exact ⟨congrArg Team.p eq.1,congrArg Team.x eq.1,congrArg Team.p eq.2,congrArg Team.x eq.2⟩
end FourCalendar2742
end

section
theorem FourCalendar2742.exception : pinwheel_four_team_exception_core_property := FourCalendar2742.source FourCalendar2742.all_checked
end

theorem pinwheel_four_team_fold_exception_has_three_five_core : pinwheel_four_team_exception_core_property := by exact FourCalendar2742.exception
