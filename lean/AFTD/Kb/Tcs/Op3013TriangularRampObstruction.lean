import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_triangular_ramp_obstruction

Topic: automata   Node: 482178d5244f

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. A limitation of the decreasing jumps tested in the campaign for op_3013_linear_upper_bound_width_finite_languages. Experiment 85979 and backward.md. Signed times are measured relative to the end of the word.

For all k,K≥1 and h≥0 there is an explicit array of pulses with positive excess e and a pulse at time −D, for every integer D>(k+4)²K+2h. No target t in the last k+1 excess lengths permits a choice p among the first K pulses from t−e and a jump δ≥0 with |aδ+t|≤h for any 1≤a≤k that then takes t among the first K pulses from p+δ. The test among allows even more choices, excluding only those that skip K consecutive pulses. The obstruction concerns this restricted schedule.
-/

namespace GateWidth.Triangular

def rows (k : ℤ) : ℤ := (k+4)^2
def size (k : ℤ) : ℤ := 10*(rows k)^2
def offset (k D j : ℤ) : ℤ := j*(size k+j)*D
def span (k D : ℤ) : ℤ := offset k D (rows k)+D
def pulse (k K D t : ℤ) : Prop :=
  ∃ i j b : ℤ, 1 ≤ i ∧ i ≤ k+4 ∧ i ≤ j ∧ j ≤ rows k ∧ 0 ≤ b ∧ b < i*K ∧
    t= -i*span k D+offset k D j+b

/-- A necessary condition for choosing one of the first K hits at or after r.
Any intervening block of K consecutive hits is enough to rule it out. -/
def among (k K D r p : ℤ) : Prop :=
  pulse k K D p ∧ r ≤ p ∧ ∀ b, r ≤ b → (∀ c : ℤ, 0 ≤ c → c < K → pulse k K D (b+c)) → p < b+K

structure Params (k K h D : ℤ) : Prop where
  kp : 1 ≤ k
  Kp : 1 ≤ K
  hp : 0 ≤ h
  big : (k+4)^2*K+2*h < D

namespace Params
variable {k K h D i j b p a t δ : ℤ} (P : Params k K h D)
set_option maxHeartbeats 2000000

include P
lemma row : k+4 < rows k := by
  unfold rows
  nlinarith only [P.kp]

lemma bound : (k+4)*K+2*h < D := by
  have r := P.row
  unfold rows at r
  linarith only [P.big,mul_le_mul_of_nonneg_right r.le (show 0 ≤ K by linarith [P.Kp])]

lemma dp : 0 < D := by
  have := P.bound
  have := P.kp
  have := P.Kp
  have := P.hp
  have hp : 0 < (k+4)*K := by positivity
  omega

lemma mono {l : ℤ} (lj : l ≤ j) (lp : 0 ≤ l) :
    offset k D l ≤ offset k D j := by
  have d := P.dp
  have sz : 0 ≤ size k := by unfold size; positivity
  unfold offset
  gcongr
  omega

lemma off (ij : 1 ≤ i) : D < offset k D i := by
  have rp : 0 < rows k := by linarith only [P.kp,P.row]
  have d := P.dp
  have sz : 0 < size k := by unfold size; positivity
  have m := P.mono ij (by decide : (0:ℤ) ≤ 1)
  unfold offset at m ⊢
  linarith only [m,mul_pos sz d]

lemma widths (up : i ≤ k+4) : i*K+2*h < D := by
  linarith only [P.bound,mul_le_mul_of_nonneg_right up (show 0 ≤ K by linarith [P.Kp])]

lemma room : k*(offset k D (k+2)+2*D)+h < span k D := by
  have kr := P.kp
  have d := P.dp
  have sz : 0 ≤ size k := by unfold size; positivity
  have grow : k*(k+2)+2*k  ≤  rows k := by unfold rows; nlinarith only [kr]
  have grow' : k+2 ≤ rows k := by linarith only [P.row]
  have d1 : 1 ≤ size k+rows k := by linarith only [sz,P.row,kr]
  have big : k*((k+2)*(size k+(k+2))+2)  ≤  rows k*(size k+rows k) := by
    calc
      _  ≤  k*((k+2)*(size k+rows k)+2*(size k+rows k)) := by
        apply mul_le_mul_of_nonneg_left _ (by omega)
        exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (by omega)) (by omega)
      _ = (k*(k+2)+2*k)*(size k+rows k) := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right grow (by omega)
  have hh : h < D := by
    have := P.bound
    have := P.hp
    have := P.Kp
    have : 0 < (k+4)*K := by positivity
    omega
  unfold span offset
  linarith only [mul_le_mul_of_nonneg_right big d.le,hh]

lemma gap (ip : 1 ≤ i) (ij : i < j) (jr : j ≤ rows k) :
    i*(offset k D j-offset k D (j-1))+D  ≤  offset k D j := by
  have jp : 1 ≤ j := by omega
  have js : j^2  ≤  (rows k)^2 := by gcongr
  have lb : 0 ≤ (rows k)^2 := sq_nonneg _
  have ar : (j-1)*(2*j-1)+1 ≤ size k+j*j := by
    unfold size
    nlinarith only [js,lb,jp]
  have sz : 0 ≤ size k := by unfold size; positivity
  have tot : i*(size k+2*j-1)+1  ≤  j*(size k+j) := by
    have h₁ := mul_le_mul_of_nonneg_right (show i ≤ j-1 by omega)
      (show 0 ≤ size k+2*j-1 by omega)
    linarith only [ar,h₁]
  unfold offset
  linarith only [mul_le_mul_of_nonneg_right tot P.dp.le]

lemma sp : 0 < span k D := by
  have r := P.row
  have u := P.kp
  have y := P.off (show 1 ≤ rows k by omega)
  unfold span
  have := P.dp
  omega

lemma row_bounds (ip : 1 ≤ i) (im : i ≤ k+4) (ij : i ≤ j) (jr : j ≤ rows k)
    (bp : 0 ≤ b) (bi : b < i*K) :
    0 < offset k D j+b ∧ offset k D j+b+2*h < span k D := by
  have := P.widths im
  have := P.mono jr (by omega)
  have := P.off (show 1 ≤ j by omega)
  have := P.dp
  unfold span
  omega

omit P in
lemma cluster (ip : 1 ≤ i) (im : i ≤ k+4) (ij : i ≤ j) (jr : j ≤ rows k)
    (bp : 0 ≤ b) (bi : b+K ≤ i*K) :
    ∀ c : ℤ, 0 ≤ c → c < K → pulse k K D (-i*span k D+offset k D j+b+c) := by
  intro c cp ck
  exact ⟨i,j,b+c,ip,im,ij,jr,by omega,by omega,by ring⟩

lemma start_row {r : ℤ} (ip : 1 ≤ i) (im : i ≤ k+1)
    (early : -((i+1)*span k D) < r) (l : among k K D r p) :
    -(i+1)*span k D+offset k D (i+1) ≤ p := by
  obtain ⟨⟨a,j,b,ap,am,aj,jr,bp,bm,rfl⟩,lo,_⟩ := l
  have small := (P.row_bounds ap am aj jr bp bm).2
  have ai : a ≤ i+1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show i+2 ≤ a by omega) P.sp.le
    linarith only [this,early,lo,small,P.hp]
  rcases eq_or_lt_of_le ai with eq|lt
  · subst a
    have := P.mono aj (by omega)
    omega
  have lt1 := mul_le_mul_of_nonneg_right (show a ≤ i by omega) P.sp.le
  have xx := P.mono (show i+1 ≤ rows k by have := P.row; omega) (by omega)
  have yy := (P.row_bounds ap am aj jr bp bm).1
  have same : offset k D (rows k)+D=span k D := rfl
  linarith only [lt1,xx,yy,same,P.dp]

lemma earlier_cluster (ip : 1 ≤ i) (im : i ≤ k+1) (ij : i ≤ j) (jr : j ≤ rows k)
    (bp : 0 ≤ b) (bi : b < i*K)
    (l : among k K D (-i*span k D+offset k D j+b-span k D) p) :
    p  <  -(i+1)*span k D+offset k D (max j (i+1))+b+K := by
  have u := P.row
  have mono := P.mono (show j ≤ max j (i+1) by omega) (by omega)
  apply l.2.2 _ (by linarith only [mono])
  exact cluster (k:=k) (K:=K) (D:=D) (by omega) (by omega) (by omega) (by omega) bp (by
    rw [add_mul,one_mul]; omega)

lemma forced (ip : 1 ≤ i) (im : i ≤ k+1) (ij : i ≤ j) (jr : j ≤ rows k)
    (bp : 0 ≤ b) (bi : b < i*K) (ap : 1 ≤ a) (am : a ≤ k) (d0 : 0 ≤ δ)
    (low : i*span k D-offset k D j-b-h ≤ a*δ)
    (up : a*δ ≤ i*span k D-offset k D j-b+h)
    (first : among k K D (-i*span k D+offset k D j+b-span k D) p)
    (second : among k K D (p+δ) (-i*span k D+offset k D j+b)) : False := by
  have fp := first.2.1
  have sp := second.2.1
  have row := P.row_bounds ip (by omega) ij jr bp bi
  have dr := P.dp
  have hr := P.hp
  have kp := P.Kp
  have rp := P.row
  have W := P.widths (show i+1 ≤ k+4 by omega)
  rw [add_mul,one_mul] at W
  have r := P.earlier_cluster ip im ij jr bp bi first
  have ia : i ≤ a := by
    by_contra! g
    have s := mul_le_mul_of_nonneg_right (show a+1 ≤ i by omega) P.sp.le
    have e := mul_le_mul_of_nonneg_left (show δ ≤ span k D by linarith only [fp,sp]) (show 0 ≤ a by omega)
    linarith only [s,e,low,row.2,hr]
  rcases eq_or_lt_of_le ij with eq|lt
  · subst j
    rcases eq_or_lt_of_le ia with eq|lt
    · subst a
      have st := P.start_row ip im (by linarith only [row.1]) first
      have h₁ := mul_le_mul_of_nonneg_left sp (show 0 ≤ i by omega)
      have h₂ := mul_le_mul_of_nonneg_left st (show 0 ≤ i by omega)
      have big : (i+1)*(b+h) < i*(i+1)*D := by
        have h₃ := mul_le_mul_of_nonneg_left (show D ≤ i*D by
          simpa using mul_le_mul_of_nonneg_right ip dr.le) (show 0 ≤ i+1 by omega)
        have h₄ := mul_lt_mul_of_pos_left (show b+h < D by omega) (show 0 < i+1 by omega)
        linarith only [h₃,h₄]
      unfold offset at h₁ h₂ low
      linarith only [h₁,h₂,low,big,mul_nonneg (show 0 ≤ i by omega) hr]
    rw [max_eq_right (show i ≤ i+1 by omega)] at r
    have x : a*(span k D-δ) ≥ span k D-h := by
      have := mul_le_mul_of_nonneg_right (show i+1 ≤ a by omega) P.sp.le
      linarith only [this,up,row.1]
    have y : a*(offset k D (i+1)+2*D) ≤ k*(offset k D (k+2)+2*D) := by
      have sz := P.off (show 1 ≤ i+1 by omega)
      exact mul_le_mul am (add_le_add_left (P.mono (by omega : i+1 ≤ k+2) (by omega)) _)
        (by omega) (by omega)
    have bound : offset k D (i+1)+2*D < span k D-δ := by
      by_contra! bad
      have := mul_le_mul_of_nonneg_left bad (show 0 ≤ a by omega)
      linarith only [this,x,y,P.room]
    have hi := second.2.2 (-(i+1)*span k D+offset k D (rows k)+0)
      (by have e : span k D=offset k D (rows k)+D := rfl
          linarith only [bound,r,e,W,bi,hr])
      (cluster (k:=k) (K:=K) (D:=D) (by omega) (by omega) (by omega) le_rfl le_rfl
        (by rw [add_mul,one_mul]; have := mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ K by omega); omega))
    have e : span k D=offset k D (rows k)+D := rfl
    have km : K < D := by have := mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ K by omega); omega
    linarith only [hi,e,row.1,km]
  rw [max_eq_left (show i+1 ≤ j by omega)] at r
  have x : i*(span k D-δ) ≥ offset k D j+b-h := by
    have := mul_le_mul_of_nonneg_right ia d0
    linarith only [this,up]
  have iw : i*(b+K)+h < D := by
    have y := mul_le_mul_of_nonneg_right (show i+1 ≤ k+4 by omega) (show 0 ≤ K by omega)
    have z := mul_le_mul_of_nonneg_right (show i ≤ k+4 by omega)
      (show 0 ≤ (k+4)*K by have := P.kp; positivity)
    have w := mul_le_mul_of_nonneg_left (show b+K ≤ (k+4)*K by linarith only [y,bi])
      (show 0 ≤ i by omega)
    linarith only [P.big,w,z,hr]
  have bound : offset k D j-offset k D (j-1)+b+K < span k D-δ := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left bad (show 0 ≤ i by omega)
    linarith only [this,P.gap ip lt jr,x,iw,bp]
  have z := mul_le_mul_of_nonneg_right ip (show 0 ≤ K by omega)
  have hi := second.2.2 (-i*span k D+offset k D (j-1)+0)
    (by linarith only [bound,r])
    (cluster (k:=k) (K:=K) (D:=D) ip (by omega) (by omega) (by omega) le_rfl (by omega))
  have grow : D ≤ offset k D j-offset k D (j-1) := by
    have sz : 0 ≤ size k := by unfold size; positivity
    have := mul_le_mul_of_nonneg_right (show 1 ≤ size k+2*j-1 by omega) dr.le
    unfold offset
    linarith only [this]
  linarith only [grow,hi,W,hr,bp,bi]
end Params
end GateWidth.Triangular

open GateWidth.Triangular in
theorem op_3013_triangular_ramp_obstruction (k K h D : ℤ)
    (kp : 1 ≤ k) (Kp : 1 ≤ K) (hp : 0 ≤ h) (big : (k+4)^2*K+2*h < D) :
    0 < span k D ∧ pulse k K D (-D) ∧
      ∀ t p δ a : ℤ, -(k+1)*span k D ≤ t → 1 ≤ a → a ≤ k → 0 ≤ δ →
      |a*δ+t| ≤ h → among k K D (t-span k D) p → ¬among k K D (p+δ) t := by
  have P : Params k K h D := ⟨kp,Kp,hp,big⟩
  have rp := P.row
  refine ⟨P.sp,⟨1,rows k,0,by omega,by omega,by omega,le_rfl,le_rfl,by omega,?_⟩,?_⟩
  · unfold span
    ring
  intro t p δ a tgt ap am d0 err first second
  obtain ⟨i,j,b,ip,im,ij,jr,bp,bi,ht⟩ := second.1
  subst t
  have bound : i ≤ k+1 := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_right (show k+2 ≤ i by omega) P.sp.le
    have row := P.row_bounds ip im ij jr bp bi
    linarith only [this,tgt,row.2,hp]
  rw [abs_le] at err
  apply P.forced ip bound ij jr bp bi ap am d0 _ _ first second <;> linarith only [err.1,err.2]
