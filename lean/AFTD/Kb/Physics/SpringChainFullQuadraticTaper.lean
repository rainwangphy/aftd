import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticGapLower

/-!
# spring_chain_full_quadratic_taper

Topic: classical_mechanics   Node: 2440b8dfa8da

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Multiply the full mode by h−q² where q is distance with sign from the center. Telescope the local fluxes of q and q³ to eliminate both moments from the squared residual, using an additional square identity for the antisymmetric difference. Bound the resulting scalar quadratic.

For the tridiagonal operator H on sites 0 through 2L with zero endpoint bonds and bond squares i(2L+1−i), take a mode u at x normalized to one at site zero. Let h≥10000, L(L+1)≤101h/100, |x|≤h/100 and |x−z|≤1. With wᵢ=(h−(i−L)²)uᵢ the squared norm of (H−z)w plus h²/20 times that of u is at most seven times the squared norm of w.
-/

open Finset CradleSegment
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600

namespace CradleTaper
noncomputable section
variable {N : ℕ} {b u : Seq} {x a : ℝ}

def q (L : ℝ) (i : ℕ) := (i:ℝ)-L
def vel (b u : Seq) (i : ℕ) := b (i+1)*u (i+1) - b i*u (i-1)
def flux (F G : ℝ → ℝ) (x L : ℝ) (b u : Seq) (i : ℕ) :=
  F (q L i) * (b i*u (i-1))^2 + F (q L i-1)*(b i*u i)^2 -
    x*(F (q L i)-G (q L i))*(b i*u (i-1))*u i
def tilt (F G : ℝ → ℝ) (L : ℝ) (b u : Seq) (i : ℕ) :=
  (F (q L i)-G (q L i))*(b i*u (i-1))*u i
def bend (L : ℝ) (b u : Seq) (i : ℕ) :=
  (q L i-1)^2*(b i*u i)^2 - (q L i)^2*(b i*u (i-1))^2

lemma qnext (L : ℝ) (i : ℕ) : q L (i+1)=q L i+1 := by unfold q;push_cast;ring

lemma cancel (w : Seq) (start : w 0=0) (stop : w (N+1)=0) :
    ∑ i ∈ range (N+1), (w (i+1)-w i)=0 := by
  rw [sum_range_sub w,stop,start,sub_zero]

lemma moment (L a x r l b c u v w : ℝ)
    (e : b*u+c*w=x*v) (bl : b^2=a-L*(L-1)) (br : c^2=a-(L+1)*L)
    (F G : ℝ → ℝ) (d : F (L+1)-F L=G L+G (L+1)) (h : r=F (L+1)-F L)
    (k : l=F L-F (L-1)) :
    (F (L+1)*(c*v)^2 + F L*(c*w)^2 - x*(F (L+1)-G (L+1))*(c*v)*w) -
    (F L*(b*u)^2 + F (L-1)*(b*v)^2 - x*(F L-G L)*(b*u)*v) =
    (-2*L*F L + r*(a-(L+1)*L)+l*(a-L*(L-1))-x^2*G L)*v^2 := by
  rw [h,k]
  linear_combination (F L*(c*w-b*u)-x*G L*v)*e +
    F (L+1)*v^2*br - F (L-1)*v^2*bl - x*c*v*w*d

lemma moments (L a : ℝ) (e : mode N b x u) (b0 : b 0=0) (bn : b (N+1)=0)
    (law : ∀ i, i ≤ N+1 → b i^2=a-q L i*(q L i-1))
    (F G : ℝ → ℝ) (d : ∀ y, F (y+1)-F y=G y+G (y+1)) :
    (∑ i ∈ range (N+1), (-2*q L i*F (q L i) +
       (F (q L i+1)-F (q L i))*(a-(q L i+1)*q L i)+
       (F (q L i)-F (q L i-1))*(a-q L i*(q L i-1))-x^2*G (q L i))*u i^2)=0 ∧
    (∑ i ∈ range (N+1), (F (q L i)*u i*vel b u i+x*G (q L i)*u i^2))=0 := by
  constructor
  · rw [←cancel (N:=N) (flux F G x L b u) (by simp [flux,b0]) (by simp [flux,bn])]
    apply sum_congr rfl
    intro i hi
    have e1 := e.2 i (by rw [mem_range] at hi;omega)
    have h := law (i+1) (by rw [mem_range] at hi;omega)
    rw [qnext,add_sub_cancel_right] at h
    unfold flux
    rw [qnext,add_sub_cancel_right,Nat.add_sub_cancel]
    exact (moment _ _ _ _ _ _ _ _ _ _ e1 (law i (mem_range.mp hi).le) h F G (d _) rfl rfl).symm
  rw [←cancel (N:=N) (tilt F G L b u) (by simp [tilt,b0]) (by simp [tilt,bn])]
  apply sum_congr rfl
  intro i hi
  have h := e.2 i (by rw [mem_range] at hi;omega)
  unfold act at h
  unfold tilt vel
  rw [qnext,Nat.add_sub_cancel]
  linear_combination -G (q L i)*u i*h - b (i+1)*u i*u (i+1)*d (q L i)

lemma square (L a : ℝ) (e : mode N b x u) (b0 : b 0=0) (bn : b (N+1)=0)
    (law : ∀ i, i ≤ N+1 → b i^2=a-q L i*(q L i-1)) :
    (∑ i ∈ range (N+1), ((q L i)^2*(vel b u i)^2 -
      ((4*a-x^2-12)*(q L i)^2-4*(q L i)^4+4*a)*u i^2))=0 := by
  rw [←cancel (N:=N) (fun i => 2*bend L b u i) (by simp [bend,b0]) (by simp [bend,bn])]
  apply sum_congr rfl
  intro i hi
  have h := e.2 i (by rw [mem_range] at hi;omega)
  have w := law (i+1) (by rw [mem_range] at hi;omega)
  rw [qnext,add_sub_cancel_right] at w
  unfold act at h
  unfold bend vel
  rw [qnext,Nat.add_sub_cancel]
  linear_combination -(q L i)^2*(b i*u (i-1)+b (i+1)*u (i+1)+x*u i)*h +
    2*(q L i+1)^2*(u i)^2*w + 2*(q L i-1)^2*(u i)^2*law i (mem_range.mp hi).le

lemma residual (L h z : ℝ) (e : mode N b x u) (b0 : b 0=0)
    (i : ℕ) (hi : i ≤ N) :
    let w := fun j => (h-(q L j)^2)*u j
    act b w i-z*w i = ((x-z)*(h-(q L i)^2)-x)*u i-2*q L i*vel b u i := by
  intro w
  have r := e.2 i hi
  unfold act at r
  unfold act w vel
  rw [qnext]
  by_cases l : i=0
  · rw [l,b0] at r ⊢
    linear_combination (h-(q L 0)^2-1)*r
  rw [show q L (i-1)=q L i-1 by unfold q;rw [Nat.cast_sub (by omega),Nat.cast_one];ring]
  linear_combination (h-(q L i)^2-1)*r


def debit (m a h x t : ℝ) :=
  -m^2+(12*h-25/2-4*t*x)*m+15/4*a+t*x-6*h^2

lemma loss {m a h x t : ℝ} (ph : 10000 ≤ h) (cap : a ≤ 101*h/100) (pm : 0 ≤ m)
    (sm : m ≤ a/2) (sx : |x| ≤ h/100) (st : |t| ≤ 1) :
    debit m a h x t ≤ -(h^2/20) := by
  have s : |t*x| ≤ h/100 := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) st).trans sx
  have sp : 0 ≤ h := by linarith
  have c : m ≤ 101*h/200 := by linarith
  unfold debit
  linarith only [sq_nonneg (m-h/2),mul_le_mul_of_nonneg_right c sp,
    mul_le_mul_of_nonneg_right (abs_le.mp s).1 pm,(abs_le.mp s).2,cap,pm,
    mul_le_mul_of_nonneg_right ph sp,ph,sp,sq_nonneg h]

lemma combine (N : ℕ) (Q V U : Seq) (a h x t : ℝ)
    (m1 : (∑ i ∈ range (N+1), (-2*Q i*Q i+((Q i+1)-Q i)*(a-(Q i+1)*Q i)+
      (Q i-(Q i-1))*(a-Q i*(Q i-1))-x^2*(1/2))*U i^2)=0)
    (m3 : (∑ i ∈ range (N+1), (-2*Q i*(Q i)^3+((Q i+1)^3-(Q i)^3)*(a-(Q i+1)*Q i)+
      ((Q i)^3-(Q i-1)^3)*(a-Q i*(Q i-1))-x^2*(3/2*(Q i)^2-1/4))*U i^2)=0)
    (t1 : (∑ i ∈ range (N+1), (Q i*U i*V i+x*(1/2)*U i^2))=0)
    (t3 : (∑ i ∈ range (N+1), ((Q i)^3*U i*V i+x*(3/2*(Q i)^2-1/4)*U i^2))=0)
    (sq : (∑ i ∈ range (N+1), ((Q i)^2*(V i)^2 -
      ((4*a-x^2-12)*(Q i)^2-4*(Q i)^4+4*a)*U i^2))=0) :
    (∑ i ∈ range (N+1), (((t*(h-Q i^2)-x)*U i-2*Q i*V i)^2 -
      (t^2+6)*((h-Q i^2)*U i)^2 - debit ((4*a-x^2)/8) a h x t * U i^2))=0 := by
  let r := ((4*a-x^2)/8+26+4*t*x-12*h)/4
  have z := congrArg₂ (·+·) (congrArg (fun w : ℝ => r*w) m1)
    (congrArg₂ (·+·) (congrArg (fun w : ℝ => 11/4*w) m3)
      (congrArg₂ (·+·) (congrArg (fun w : ℝ => -4*(t*h-x)*w) t1)
        (congrArg₂ (·+·) (congrArg (fun w : ℝ => 4*t*w) t3)
          (congrArg (fun w : ℝ => 4*w) sq))))
  simp only [mul_zero,add_zero,mul_sum,←sum_add_distrib] at z
  refine Eq.trans (sum_congr rfl ?_) z
  intro i _
  unfold r debit
  ring

end
end CradleTaper

open CradleTaper

theorem spring_chain_full_quadratic_taper {L : ℕ} {b u : ℕ → ℝ} {x z h : ℝ}
    (b0 : b 0=0) (bn : b (2*L+1)=0)
    (law : ∀ i : ℕ, i ≤ 2*L+1 → b i^2=(i:ℝ)*(2*L+1-i))
    (e : CradleSegment.mode (2*L) b x u)
    (ph : 10000 ≤ h) (cap : (L:ℝ)*(L+1) ≤ 101*h/100)
    (sx : |x| ≤ h/100) (st : |x-z| ≤ 1) :
    let w := fun i : ℕ => (h-((i:ℝ)-L)^2)*u i
    (∑ i ∈ Finset.range (2*L+1), (CradleSegment.act b w i-z*w i)^2) +
      h^2/20*(∑ i ∈ Finset.range (2*L+1), u i^2) ≤
      7*(∑ i ∈ Finset.range (2*L+1), w i^2) := by
  intro w
  let a := (L:ℝ)*(L+1)
  have form (i) (hi : i ≤ 2*L+1) : b i^2=a-q L i*(q L i-1) := by
    rw [law i hi];unfold a q;ring
  obtain ⟨m1,t1⟩ := moments L a e b0 bn form (fun y => y) (fun _ => 1/2) (by intro;ring)
  obtain ⟨m3,t3⟩ := moments L a e b0 bn form (fun y => y^3) (fun y => 3/2*y^2-1/4) (by intro;ring)
  have val := combine (2*L) (q L) (vel b u) u a h x (x-z) m1 m3 t1 t3 (square L a e b0 bn form)
  have pos : 0 ≤ (4*a-x^2)/8 := by
    by_contra! c
    have n : (∑ i ∈ range (2*L+1), (-2*q L i*q L i+((q L i+1)-q L i)*(a-(q L i+1)*q L i)+
        (q L i-(q L i-1))*(a-q L i*(q L i-1))-x^2*(1/2))*u i^2)<0 := by
      apply sum_neg'
      · intro i _
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [sq_nonneg (q L i),c]) (sq_nonneg _)
      exact ⟨0,mem_range.mpr (by omega),mul_neg_of_neg_of_pos
        (by linarith only [sq_nonneg (q L 0),c]) (by rw [e.1];norm_num)⟩
    exact n.ne m1
  have neg := loss ph cap pos (by linarith [sq_nonneg x]) sx st
  have t2 := sq_le_sq.mpr (show |x-z| ≤ |(1:ℝ)| by simpa using st)
  rw [mul_sum,mul_sum,←sum_add_distrib,←sub_nonpos,←sum_sub_distrib]
  rw [←val]
  apply sum_le_sum
  intro i hi
  change (act b w i-z*w i)^2 + _ - _ ≤ _
  have r := residual L h z e b0 i (by rw [mem_range] at hi;omega)
  change act b w i-z*w i = _ at r
  rw [r]
  change _+h^2/20*u i^2-7*w i^2 ≤ _-( (x-z)^2+6)*w i^2-debit _ _ _ _ _*u i^2
  linarith only [mul_le_mul_of_nonneg_right neg (sq_nonneg (u i)),
    mul_le_mul_of_nonneg_right t2 (sq_nonneg (w i))]
