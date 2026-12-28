import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013SynchronizedRampObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_proportional_chain_obstruction

Topic: automata   Node: ab6ea290f9b3

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See the proportional chains in backward.md and experiments 86340, 86341 and 86344.

Take signed times ending at 0, excess zE and the pulses of GateWidth.Phase at unit E. The conditions in Route.Data permit no hit clock with final target t, jump satisfying |aδ+zt|≤h and post-jump gates at nominal targets v satisfying |av−bt|≤h on a strictly decreasing list of rows from b≤k−z to a≥1. Every lookup from the second visit on may take any of the first K pulses. This holds for arbitrary synchronization with e−δ≤W. When W≥4(k+1)²B it also holds with no such restriction for an initial ordinal lookup and a nonnegative jump. A common grid therefore obstructs any fixed finite menu of rational jump and positive coast ratios proportional to the distance of the target from the end. This concerns the specified schedules only.
-/

namespace GateWidth.Phase.Route
set_option maxHeartbeats 1800000

/-- At nominal target v in row b start a search at y. Stop at t or coast
to a later gate with target u. All chosen releases are among the first K
in the relaxed sense of Phase.among. -/
inductive Walk (E B D K h a t : ℤ) : ℤ → ℤ → ℤ → Prop
  | last {y} (ok : among E B D K h y t) : Walk E B D K h a t a t y
  | more {b v y r i u} (ai : a ≤ i) (ib : i < b) (move : v < u)
      (near : |a*v-b*t| ≤ h) (ok : among E B D K h y r)
      (next : Walk E B D K h a t i u (r+u-v)) : Walk E B D K h a t b v y

structure Data (k K h B D W E : ℤ) : Prop where
  kp : 1 ≤ k
  pos : 1 ≤ K
  err : 0 ≤ h
  time : 0 ≤ W
  sep : 4*(h+k*K) < D
  space : k*k*D + 3*D < B
  big : k*(k*W+h)+k*k*D+3*(h+k*K) < E
  full : B+D+K+h < E

variable {k K h B D W E a b i z t p v y δ j : ℤ}

lemma Walk.facts (run : Walk E B D K h a t b v y) (hp : 0 ≤ h) :
    y ≤ v ∧ |a*v-b*t| ≤ h ∧ pulse E B D K h t := by
  induction run with
  | last ok => exact ⟨ok.2.1,by simpa using hp,ok.1⟩
  | more ai ib move near ok next ih => exact ⟨by have := ok.2.1; omega,near,ih.2.2⟩

lemma Data.bounds (d : Data k K h B D W E) :
    K ≤ h+k*K ∧ 0<D ∧ 0<B ∧ D<B ∧ 0<E ∧ k*W+2*h<E := by
  obtain ⟨kp,Kp,hp,wp,sep,space,big,full⟩ := d
  have mul (x : ℤ) (hx : 0 ≤ x) : x ≤ k*x := by
    simpa using mul_le_mul_of_nonneg_right kp hx
  have := mul K (by omega)
  have dp : 0<D := by omega
  have kw := mul_nonneg (show 0 ≤ k by omega) wp
  have := mul (k*W+h) (by omega)
  have : 0 ≤ k*k*D := by positivity
  omega

lemma orient {r s : ℤ} (ap : 1 ≤ a) (ir : |i| ≤ k)
    (_hp : 0 ≤ h) (_Kp : 1 ≤ K) (close : |t+a*s| ≤ K)
    (err : |a*r-i*t| ≤ h) : |r+i*s| ≤ h+k*K := by
  have one : |r+i*s| ≤ |a| * |r+i*s| := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ |a| from ap.trans (le_abs_self _)) (abs_nonneg (r+i*s))
  rw [← abs_mul,show a*(r+i*s)=a*r-i*t+i*(t+a*s) by ring] at one
  have u := abs_add_le (a*r-i*t) (i*(t+a*s))
  rw [abs_mul i] at u
  exact one.trans (u.trans (add_le_add err
    (mul_le_mul ir close (abs_nonneg _) (by have := abs_nonneg i; omega))))

def center (E B D a j : ℤ) := E-(j*B+a*D)
def prev (E B D i j : ℤ) := -i*E+point B D i (j-1)

lemma margin (d : Data k K h B D W E) (ap : 1 ≤ a) (ai : a ≤ i) (ik : i ≤ k) :
    0 ≤ i*(i-a)*D ∧ i*(i-a)*D ≤ k*k*D := by
  have dp := d.bounds.2.1
  have ip : 0 < i := by omega
  have ia : 0 ≤ i-a := by omega
  exact ⟨by positivity,mul_le_mul_of_nonneg_right
    (mul_le_mul ik (show i-a ≤ k by omega) ia (by omega)) dp.le⟩

lemma gap (d : Data k K h B D W E) (ap : 1 ≤ a) (ai : a ≤ i) (ik : i ≤ k) (jj : ℤ) :
    -(i*B) ≤ prev E B D i jj+i*center E B D a jj ∧
    prev E B D i jj+i*center E B D a jj ≤ -(i*B)+k*k*D := by
  have eq : prev E B D i jj+i*center E B D a jj = -(i*B)+i*(i-a)*D := by
    unfold prev point center; ring
  rw [eq]
  have := margin d ap ai ik
  omega

lemma canUse (d : Data k K h B D W E) (ap : 1 ≤ a) (ai : a ≤ i) (ik : i ≤ k)
    (jp : 0 ≤ j) (cap : j*B+a*D ≤ k*W+h) :
    point B D i (j-1)+K+h < E := by
  have := d.bounds
  have dp : 0 < D := by omega
  have bp : 0 < B := by omega
  have ip : 0 < i := by omega
  have pos : 0 ≤ j*B+a*D := by positivity
  have len := mul_le_mul ik cap pos (show 0 ≤ k by omega)
  have extra := (margin d ap ai ik).2
  have ipos : 0 ≤ i*B := by positivity
  have big := d.big
  unfold point
  linarith only [len,extra,ipos,big,d.err,d.pos,this.1,mul_le_mul_of_nonneg_right d.kp (show 0 ≤ K by have := d.pos; omega)]

lemma before (d : Data k K h B D W E) (ap : 1 ≤ a) (jp : 1 ≤ j)
    (cap : j*B+a*D ≤ k*W+h) (close : |t+a*center E B D a j| ≤ K)
    (run : Walk E B D K h a t b v y)
    (ab : a ≤ b) (bk : b ≤ k) (low : y ≤ prev E B D b j) : False := by
  have bd := d.bounds
  have kp := d.pos
  have hp := d.err
  have sep := d.sep
  have sp := d.space
  have near (i r : ℤ) (ai : a ≤ i) (ik : i ≤ k) (err : |a*r-i*t| ≤ h) :=
    abs_le.mp (orient ap (show |i| ≤ k by rw [abs_le]; omega) hp kp close err)
  have block (i : ℤ) (ai : a ≤ i) (ik : i ≤ k) (c : ℤ) (cp : 0 ≤ c) (ck : c < K) :
      pulse E B D K h (prev E B D i j+c) :=
    ⟨i,j-1,c,by omega,by omega,cp,ck,canUse d ap ai ik (by omega) cap,rfl⟩
  induction run with
  | last ok =>
    have c := ok.2.2 _ low (block a le_rfl bk)
    have eq : prev E B D a j + a*center E B D a j = -(a*B) := by
      unfold prev point center; ring
    have ba : B ≤ a*B := by simpa using mul_le_mul_of_nonneg_right ap bd.2.2.1.le
    rw [abs_le] at close
    omega
  | @more b v y r i u ai ib _ err ok next ih =>
    have c := ok.2.2 _ low (block b ab bk)
    have b0 := (gap d ap ab bk j).2
    have i0 := (gap d ap ai (by omega : i ≤ k) j).1
    have v0 := near b v ab bk err
    have u0 := near i u ai (by omega) (next.facts hp).2.1
    have drop := mul_le_mul_of_nonneg_right (show i+1 ≤ b by omega) bd.2.2.1.le
    rw [add_mul,one_mul] at drop
    exact ih ai (by omega) (by omega)

lemma targetRow (d : Data k K h B D W E) (zp : 1 ≤ z)
    (ap : 1 ≤ a) (ak : a ≤ k) (lo : z*E-δ ≤ W) (hi : δ ≤ z*E)
    (err : |a*δ+z*t| ≤ h) (tgt : pulse E B D K h t) :
    ∃ j, 0 ≤ j ∧ j*B+a*D ≤ k*W+h ∧ |t+a*center E B D a j| ≤ K := by
  obtain ⟨_,dp,bp,_,ep,ew⟩ := d.bounds
  obtain ⟨i,j,c,ip,jp,cp,ck,ok,eq⟩ := tgt
  have px := row_pos bp dp ip jp
  have upper := mul_le_mul_of_nonneg_left lo (show 0 ≤ a by omega)
  have lower := mul_le_mul_of_nonneg_left hi (show 0 ≤ a by omega)
  have aw := mul_le_mul_of_nonneg_right ak d.time
  rw [abs_le] at err
  have hp := d.err
  have top : a*E+t ≤ k*W+h := by
    by_cases pos : 0 ≤ a*E+t
    · have := mul_le_mul_of_nonneg_right zp pos
      linarith only [this,upper,aw,err.2]
    have := mul_nonneg (show 0 ≤ k by have := d.kp; omega) d.time
    omega
  have bot : 0 ≤ a*E+t+h := by
    by_cases pos : a*E+t ≤ 0
    · have := mul_le_mul_of_nonpos_right zp pos
      linarith only [this,lower,err.1]
    omega
  have same : i=a := row_unique (x:=point B D i j+c+h) (y:=a*E+t+h)
    ep (by omega) (by omega) bot (by omega) (by linarith only [eq])
  subst i
  have y0 : 0 ≤ j*B+a*D := by positivity
  have := mul_le_mul_of_nonneg_right ap y0
  refine ⟨j,jp,?_,?_⟩
  · unfold point at eq
    linarith only [this,eq,top,cp]
  · rw [abs_le]
    unfold point at eq
    unfold center
    constructor <;> linarith only [eq,cp,ck]

lemma refuteWalk (d : Data k K h B D W E) (zp : 1 ≤ z)
    (ap : 1 ≤ a) (ab : a ≤ b) (bk : b+z ≤ k) (lo : z*E-δ ≤ W)
    (err : |a*δ+z*t| ≤ h) (src : pulse E B D K h p) (low : v-z*E ≤ p)
    (run : Walk E B D K h a t b v (p+δ)) : False := by
  have bd := d.bounds
  have sep := d.sep
  have sp := d.space
  have hp := d.err
  have kp := d.pos
  have dp : 0 < D := by omega
  have bp : 0 < B := by omega
  obtain ⟨endAt,vm,tgt⟩ := run.facts hp
  obtain ⟨j,jp,cap,close⟩ := targetRow d zp ap (by omega) lo
    (by omega) err tgt
  let C := center E B D a j
  have vb : -(h+k*K) ≤ v+b*C ∧ v+b*C ≤ h+k*K :=
    abs_le.mp (orient ap (show |b| ≤ k by rw [abs_le]; omega) hp kp close vm)
  have de : -(h+k*K) ≤ δ-z*C ∧ δ-z*C ≤ h+k*K := by
    have dn : |a*δ-(-z)*t| ≤ h := by simpa [sub_eq_add_neg] using err
    simpa [C,sub_eq_add_neg] using
      abs_le.mp (orient ap (show |-z| ≤ k by rw [abs_le]; omega) hp kp close dn)
  have row : 0 ≤ p+(b+z)*E ∧ p+(b+z)*E < E := by
    have db : D ≤ b*(j*B+a*D) := by
      have : 0 ≤ j*B := by positivity
      have ad : D ≤ a*D := by simpa using mul_le_mul_of_nonneg_right ap dp.le
      have m := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega)
        (show 0 ≤ j*B+a*D by omega)
      linarith
    have big := d.big
    have pos : 0 ≤ j*B+a*D := by positivity
    have sz := mul_le_mul bk cap pos (show 0 ≤ k by omega)
    have non : 0 ≤ k*k*D := mul_nonneg (mul_self_nonneg _) dp.le
    unfold C center at vb de
    constructor
    · linarith only [db,vb.1,low,sep,bd.1,kp]
    · linarith only [big,sz,non,de.1,vb.2,endAt,bd.1,kp]
  obtain ⟨I,J,c,ip,Jp,cp,ck,ok,eq⟩ := src
  have x := row_pos bp dp ip Jp
  have same : I=b+z := row_unique (x:=point B D I J+c) (y:=p+(b+z)*E)
    bd.2.2.2.2.1 (by omega) (by omega) row.1 row.2 (by linarith only [eq])
  subst I
  have lim := margin d ap (by omega : a ≤ b+z) bk
  have id : p+(b+z)*C=(b+z)*((J-j)*B)+(b+z)*(b+z-a)*D+c := by
    unfold point at eq
    unfold C center
    linarith only [eq]
  rw [add_mul b z C] at id
  rcases le_or_gt j J with early|late
  · have non : 0 ≤ (b+z)*((J-j)*B) := by
      have : 0 < b+z := by omega
      have : 0 ≤ J-j := by omega
      positivity
    have extra : D ≤ (b+z)*(b+z-a)*D := by
      have u : 1*1 ≤ (b+z)*(b+z-a) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      simpa using mul_le_mul_of_nonneg_right u dp.le
    omega
  have neg := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show J-j ≤ -1 by omega) bp.le)
    (show 0 ≤ b+z by omega)
  have drop := mul_le_mul_of_nonneg_right zp bp.le
  have prev0 := (gap d ap ab (by omega) j).1
  change -(b*B) ≤ prev E B D b j+b*C at prev0
  apply before d ap (by omega : 1 ≤ j) cap close run ab (by omega)
  linarith only [neg,drop,lim.2,id,de.2,prev0,sp,ck,sep,bd.1,hp,kp]


def width (k B : ℤ) := 4*((k+1)*B)

/-- On every complete row and the end of the preceding row, an ordinal
lookup can last only a bounded time. -/
lemma quick (d : Data k K h B D W E) (rangeY : -((k+1)*E) ≤ y)
    (ok : among E B D K h y p) : p ≤ y+width k B := by
  obtain ⟨bd,dp,bp,db,ep,_⟩ := d.bounds
  have kp := d.kp
  have kp' := d.pos
  have pay : K ≤ k*K := by simpa using mul_le_mul_of_nonneg_right d.kp (show 0 ≤ K by omega)
  have hp := d.err
  have sep := d.sep
  have sp := d.space
  have full := d.full
  have low := ok.2.1
  have neg : p < 0 := by
    obtain ⟨I,J,c,ip,_,_,ck,valid,eq⟩ := ok.1
    have m := mul_le_mul_of_nonneg_right ip ep.le
    linarith only [m,valid,eq,ck,hp]
  let i := (-y-1)/E+1
  have bot := Int.ediv_mul_le (-y-1) ep.ne'
  have hmod := Int.emod_lt_of_pos (-y-1) ep
  have sum := Int.mul_ediv_add_emod (-y-1) E
  rw [mul_comm E] at sum
  have ib : -i*E ≤ y ∧ y < -(i-1)*E := by unfold i; constructor <;> linarith
  have ip : 1 ≤ i := by unfold i; have := Int.ediv_nonneg (by omega : 0 ≤ -y-1) ep.le; omega
  have ik : i ≤ k+1 := by
    by_contra! fail
    have m := mul_le_mul_of_nonneg_right (show k+1 ≤ i-1 by omega) ep.le
    linarith only [rangeY,m,ib.2]
  have ii : 0 < i := by omega
  have step : 0 < i*B := by positivity
  have lim := mul_le_mul_of_nonneg_right ik bp.le
  have small : i*D ≤ B := by
    have a := mul_le_mul_of_nonneg_right ik dp.le
    have m := mul_le_mul_of_nonneg_right kp (show 0 ≤ k*D by positivity)
    linarith only [a,m,dp,sp]
  have kB : B ≤ (k+1)*B := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ k+1 by omega) bp.le
  have jex : ∃ j : ℤ, 0 ≤ j ∧ y+i*E ≤ point B D i j ∧ point B D i j ≤ y+i*E+i*B := by
    by_cases start : y+i*E ≤ i*(i*D)
    · refine ⟨0,le_rfl,?_⟩
      have h1 := mul_le_mul_of_nonneg_left small ii.le
      unfold point
      constructor <;> linarith only [start,ib.1,h1]
    let u := y+i*E-i*(i*D)-1
    have up : 0 ≤ u := by unfold u; omega
    let j := u/(i*B)
    have le : j*(i*B) ≤ u := Int.ediv_mul_le _ step.ne'
    have lt : u < j*(i*B)+i*B := by
      have m := Int.emod_lt_of_pos u step
      have h1 := Int.mul_ediv_add_emod u (i*B)
      rw [mul_comm (i*B)] at h1
      unfold j
      omega
    have jp : 0 ≤ j := Int.ediv_nonneg up step.le
    refine ⟨j+1,by omega,?_⟩
    unfold point
    unfold u at le lt
    constructor <;> linarith only [le,lt]
  obtain ⟨J,jp,first,fast⟩ := jex
  unfold width
  by_cases here : point B D i J+K+h < E
  · have r := ok.2.2 (-i*E+point B D i J) (by linarith only [first])
      (fun c cp ck => ⟨i,J,c,ip,jp,cp,ck,here,rfl⟩)
    linarith only [r,fast,lim,db,bd,sep,kB,step]
  by_cases one : i=1
  · rw [one] at here fast
    linarith only [here,fast,neg,kB,hp,sep,bd,kp',pay,db]
  have prev : 1 ≤ i-1 := by omega
  have sm : point B D (i-1) 0 ≤ (k+1)*B := by
    have m : (i-1)*D ≤ B := by linarith only [small,dp]
    have l := mul_le_mul (by omega : i-1 ≤ k+1) m
      (mul_nonneg (by omega) dp.le) (by omega)
    unfold point
    linarith only [l]
  have valid : point B D (i-1) 0+K+h < E := by
    have m := mul_le_mul_of_nonneg_right
      (mul_le_mul (show i-1 ≤ k by omega) (show i-1 ≤ k by omega)
        (by omega) (by omega)) dp.le
    unfold point
    linarith only [m,sp,dp,full]
  have m := row_pos bp dp prev (show (0:ℤ) ≤ 0 by omega)
  have r := ok.2.2 (-(i-1)*E+point B D (i-1) 0) (by linarith only [ib.2,m])
    (fun c cp ck => ⟨i-1,0,c,prev,le_rfl,cp,ck,valid,rfl⟩)
  linarith only [r,sm,here,fast,lim,kB,db,sep,bd,hp,kp',step,pay]

lemma Walk.short (d : Data k K h B D W E) (ap : 1 ≤ a)
    (run : Walk E B D K h a t b v y) (lo : -((k+1)*E) ≤ y) :
    v ≤ y+b*width k B := by
  have kp := d.kp
  have bp := d.bounds.2.2.1
  have wp : 0 ≤ width k B := by unfold width; positivity
  induction run with
  | last ok =>
    have m := mul_le_mul_of_nonneg_right ap wp
    linarith only [quick d lo ok,m]
  | @more b v y r i u ai ib move near ok next ih =>
    have len := ih (by have := ok.2.1; omega)
    have m := mul_le_mul_of_nonneg_right (show i+1 ≤ b by omega) wp
    linarith only [len,quick d lo ok,m]

lemma block (d : Data k K h B D W E) (zp : 1 ≤ z)
    (enough : (k+1)*width k B ≤ W) (ap : 1 ≤ a) (ab : a ≤ b) (bk : b+z ≤ k)
    (jump : 0 ≤ δ) (err : |a*δ+z*t| ≤ h)
    (first : among E B D K h (v-z*E) p)
    (run : Walk E B D K h a t b v (p+δ)) : False := by
  have bd := d.bounds
  have ep : 0 < E := by omega
  have sep := d.sep
  have kp := d.pos
  have hp := d.err
  have K0 := d.kp
  have bp : 0 < B := by omega
  obtain ⟨r,eq,_⟩ := run.facts hp
  have low := first.2.1
  have up : δ ≤ z*E := by omega
  have t0 : -(a*E)-h ≤ t := by
    rw [abs_le] at err
    by_cases neg : a*E+t ≤ 0
    · have q := mul_le_mul_of_nonpos_right zp neg
      have m := mul_le_mul_of_nonneg_left up (show 0 ≤ a by omega)
      linarith only [m,q,err.1]
    omega
  have rangeY : -((k+1)*E) ≤ v-z*E := by
    rw [abs_le] at eq
    have val := mul_le_mul_of_nonneg_left t0 (show 0 ≤ b by omega)
    have box := mul_le_mul_of_nonneg_right (show b ≤ k by omega) hp
    have kW := mul_nonneg (show 0 ≤ k by omega) d.time
    have ks := mul_nonneg (mul_self_nonneg k) (show 0 ≤ D by omega)
    have s := mul_le_mul_of_nonneg_left (show h ≤ k*W+h by omega) (show 0 ≤ k by omega)
    have big := d.big
    have a0 := mul_le_mul_of_nonneg_right ap ep.le
    have bound := mul_le_mul_of_nonneg_left bk (show 0 ≤ a*E by positivity)
    by_contra! fail
    have scaled := mul_lt_mul_of_pos_left fail (show 0 < a by omega)
    linarith only [scaled,bound,val,box,eq.1,s,big,ks,a0,bd.1,hp,kp,mul_le_mul_of_nonneg_right K0 (show 0 ≤ K by omega)]
  have pre := quick d rangeY first
  have post := run.short d ap (by omega)
  have finish := mul_le_mul_of_nonneg_right (show b+1 ≤ k+1 by omega)
    (show 0 ≤ width k B by unfold width; positivity)
  apply refuteWalk d zp ap ab bk _ err first.1 low run
  linarith only [finish,enough,pre,post]

end GateWidth.Phase.Route

open GateWidth.Phase GateWidth.Phase.Route in
theorem op_3013_proportional_chain_obstruction (k K h B D W E z : ℤ)
    (d : Data k K h B D W E) (zp : 1 ≤ z) :
    (∃ t, -(B+K+h) ≤ t ∧ t < 0 ∧ pulse E B D K h t) ∧
    (∀ t p δ a b v, 1 ≤ a → a ≤ b → b+z ≤ k → z*E-δ ≤ W → |a*δ+z*t| ≤ h →
      pulse E B D K h p → v-z*E ≤ p → ¬Walk E B D K h a t b v (p+δ)) ∧
    ((k+1)*width k B ≤ W → ∀ t p δ a b v, 1 ≤ a → a ≤ b → b+z ≤ k →
      0 ≤ δ → |a*δ+z*t| ≤ h → among E B D K h (v-z*E) p →
      ¬Walk E B D K h a t b v (p+δ)) := by
  refine ⟨?_,fun _ _ _ _ _ _ ap ab bk lo err src low => refuteWalk d zp ap ab bk lo err src low,
    fun big _ _ _ _ _ _ ap ab bk jump err first => block d zp big ap ab bk jump err first⟩
  obtain ⟨bd,dp,bp,_,_,ew⟩ := d.bounds
  have mul := mul_le_mul_of_nonneg_right d.kp dp.le
  have mul2 := mul_le_mul_of_nonneg_left mul (show 0 ≤ k by have := d.kp; omega)
  have sp := d.space
  have sep := d.sep
  have kp := d.pos
  have hp := d.err
  have pay : K ≤ k*K := by simpa using mul_le_mul_of_nonneg_right d.kp (show 0 ≤ K by omega)
  have h1 : (k+3)*D < B := by linarith only [mul2,sp]
  have ht : (k+1)*0+2*h<E := by
    have := d.time
    have kk := d.kp
    have non : 0 ≤ k*W := by positivity
    omega
  exact (op_3013_synchronized_ramp_obstruction k K h B D 0 E d.kp kp hp
    (by omega) h1 le_rfl ht d.full).1
