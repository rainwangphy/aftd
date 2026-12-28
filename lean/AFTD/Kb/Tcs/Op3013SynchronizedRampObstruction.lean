import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_synchronized_ramp_obstruction

Topic: automata   Node: 9bab69d08b61

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Limitation of optional synchronization in the campaign for op_3013_linear_upper_bound_width_finite_languages. Experiments 86011 and 86018 and backward.md. Use integer times relative to the end 0.

For positive k,K, nonnegative h,W and 3K+2h<D, (k+3)D<B, e>max((k+1)W+2h,B+D+K+h), there is an explicit pulse schedule with a pulse within B+K+h of the end. No target t and pulse p at or after t−e permit a jump δ with |aδ+t|≤h for 1≤a≤k, at most W total waiting time e−δ and t among the first K pulses from p+δ. Even arbitrary synchronization before p cannot meet these requirements.
-/

namespace GateWidth.Phase

def point (B D i j : ℤ) := i*(j*B+i*D)
def pulse (e B D K h t : ℤ) : Prop :=
  ∃ i j b : ℤ, 1 ≤ i ∧ 0 ≤ j ∧ 0 ≤ b ∧ b < K ∧
    point B D i j+K+h < e ∧ t= -i*e+point B D i j+b

/-- Release on a hit at or after r, without skipping K consecutive pulses. -/
def among (e B D K h r t : ℤ) : Prop :=
  pulse e B D K h t ∧ r ≤ t ∧
  ∀ l, r ≤ l → (∀ c : ℤ, 0 ≤ c → c < K → pulse e B D K h (l+c)) → t < l+K

variable {k K e h B D W a i j I J c b t p δ : ℤ}
set_option maxHeartbeats 1500000

lemma row_unique {x y : ℤ} (ep : 0 < e) (xp : 0 ≤ x) (xe : x < e)
    (yp : 0 ≤ y) (ye : y < e) (eq : -i*e+x= -I*e+y) : i=I := by
  rcases lt_trichotomy i I with lt|same|gt
  · have m := mul_le_mul_of_nonneg_right (show i+1 ≤ I by omega) ep.le
    linarith only [m,eq,xp,ye]
  · exact same
  · have m := mul_le_mul_of_nonneg_right (show I+1 ≤ i by omega) ep.le
    linarith only [m,eq,yp,xe]

lemma row_pos (bp : 0 < B) (dp : 0 < D) (ip : 1 ≤ i) (jp : 0 ≤ j) :
    0 < point B D i j := by
  unfold point
  positivity

lemma prev_hit (bp : 0 < B) (ip : 1 ≤ i)
    (jp : 1 ≤ j) (ok : point B D i j+K+h < e) (cp : 0 ≤ c)
    (tgt : among e B D K h (p+δ) (-i*e+point B D i j+c))
    (kb : K < B) : -i*e+point B D i (j-1) < p+δ := by
  have gap : point B D i (j-1)=point B D i j-i*B := by unfold point; ring
  have large : B ≤ i*B := by simpa using mul_le_mul_of_nonneg_right ip bp.le
  by_contra! bad
  have hi := tgt.2.2 _ bad fun x xp xk =>
    ⟨i,j-1,x,ip,by omega,xp,xk,by omega,rfl⟩
  omega

lemma exclusion (kp : 1 ≤ k) (Kp : 1 ≤ K) (hp : 0 ≤ h)
    (sep : 3*K+2*h < D) (sp : (k+3)*D < B)
    (wp : 0 ≤ W) (bound : (k+1)*W+2*h < e)
    (ap : 1 ≤ a) (ak : a ≤ k) (tot : e-δ ≤ W)
    (err : |a*δ+t| ≤ h) (src : pulse e B D K h p) (low : t-e ≤ p)
    (tgt : among e B D K h (p+δ) t) : False := by
  have dp : 0 < D := by omega
  have kd : D ≤ (k+3)*D := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ k+3 by omega) dp.le
  have bp : 0 < B := by omega
  have aw := mul_le_mul_of_nonneg_right (show a+1 ≤ k+1 by omega) wp
  have w0 : 0 ≤ a*W := mul_nonneg (by omega) wp
  have ep : 0 < e := by linarith only [bound,aw,w0,wp,hp]
  have ahead := tgt.2.1
  have small : δ ≤ e := by omega
  have de := mul_le_mul_of_nonneg_left tot (show 0 ≤ a by omega)
  have ed := mul_le_mul_of_nonneg_left small (show 0 ≤ a by omega)
  rw [abs_le] at err
  obtain ⟨i,j,c,ip,jp,cp,ck,ok,ht⟩ := tgt.1
  have x := row_pos bp dp ip jp
  have ieq : i=a := by
    apply row_unique (x:=point B D i j+c+h) (y:=t+a*e+h) ep (by omega) (by omega)
      (by linarith only [err.1,ed]) _ (by linarith only [ht])
    linarith only [de,aw,bound,err.2,wp]
  subst i
  obtain ⟨I,J,b,Ip,Jp,b0,bk,ok',ps⟩ := src
  have y := row_pos bp dp Ip Jp
  have Ieq : I=a+1 := by
    apply row_unique (x:=point B D I J+b) (y:=p+(a+1)*e) ep (by omega) (by omega)
      (by linarith only [ht,x,cp,low]) _ (by linarith only [ps])
    linarith only [ahead,err.2,de,tot,aw,bound,hp]
  subst I
  have ad := mul_le_mul_of_nonneg_right (show a+3 ≤ k+3 by omega) dp.le
  have da : 0 ≤ a*D := mul_nonneg (by omega) dp.le
  have center : -h ≤ a*(δ-e+j*B+a*D)+c ∧ a*(δ-e+j*B+a*D)+c ≤ h := by
    unfold point at ht
    constructor <;> linarith only [err.1,err.2,ht]
  have dlow : -h-K < δ-e+j*B+a*D := by
    by_contra! bad
    have m := mul_le_mul_of_nonneg_left bad (show 0 ≤ a by omega)
    have n := mul_le_mul_of_nonneg_right ap (show 0 ≤ h+K by omega)
    linarith only [m,n,center.1,ck]
  have dhigh : δ-e+j*B+a*D ≤ h := by
    by_contra! bad
    have m := mul_le_mul_of_nonneg_right ap (show 0 ≤ δ-e+j*B+a*D by omega)
    linarith only [m,bad,center.2,cp]
  rcases le_or_gt j J with le|gt
  · have mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le bp.le)
      (show 0 ≤ a+1 by omega)
    unfold point at ht ps
    linarith only [ht,ps,ahead,mul,dlow,da,sep,Kp,hp,b0,ck]
  have prev := prev_hit bp ap (show 1 ≤ j by omega) ok cp
    (p:=p) (δ:=δ) (by rwa [←ht]) (by omega)
  have mul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show J ≤ j-1 by omega) bp.le) (show 0 ≤ a+1 by omega)
  unfold point at ps prev
  linarith only [mul,ps,prev,dhigh,ad,sp,bk,sep,Kp,hp]

end GateWidth.Phase

open GateWidth.Phase in
theorem op_3013_synchronized_ramp_obstruction (k K h B D W e : ℤ)
    (kp : 1 ≤ k) (Kp : 1 ≤ K) (hp : 0 ≤ h) (sep : 3*K+2*h < D)
    (sp : (k+3)*D < B) (wp : 0 ≤ W) (bound : (k+1)*W+2*h < e)
    (full : B+D+K+h < e) :
    (∃ t, -(B+K+h) ≤ t ∧ t < 0 ∧ pulse e B D K h t) ∧
      ∀ t p δ a, 1 ≤ a → a ≤ k → e-δ ≤ W → |a*δ+t| ≤ h →
        pulse e B D K h p → t-e ≤ p → ¬among e B D K h (p+δ) t := by
  refine ⟨?_,fun t p δ a ap ak tot err src low tgt =>
    exclusion kp Kp hp sep sp wp bound ap ak tot err src low tgt⟩
  have dp : 0 < D := by omega
  have bp : 0 < B := by
    have := mul_pos (show 0 < k+3 by omega) dp
    omega
  let j := (e-D-K-h-1)/B
  have jp : 0 ≤ j := Int.ediv_nonneg (by omega) bp.le
  have lo : j*B ≤ e-D-K-h-1 := Int.ediv_mul_le _ (by omega)
  have hi : e-D-K-h-1 < j*B+B := by
    have := Int.emod_lt_of_pos (e-D-K-h-1) bp
    have eq := Int.mul_ediv_add_emod (e-D-K-h-1) B
    rw [mul_comm B] at eq
    unfold j
    omega
  refine ⟨-e+j*B+D,by omega,by omega,1,j,0,by decide,jp,le_rfl,Kp,?_,?_⟩
  · unfold point
    linarith
  · unfold point
    ring
