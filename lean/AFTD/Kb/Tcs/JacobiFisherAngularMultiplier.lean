import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularWeightShift
import AFTD.Kb.Tcs.M

/-!
# jacobi_fisher_angular_multiplier

Topic: combinatorics   Node: 354a0043e3df

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Introduce the first moment in the summation index h. Shift a binomial factor to its neighbor and use the weight shift. Three linear identities eliminate both first moments and give the multiplier recurrence.

For real L>0, q≥1, natural k and real x, q(L+k+1)P(L,q,k+1,x) equals (q+x)(x+k+1/2)(x+k+L)P(L,q+1,k,x) minus (x−1/2)(q+k+1+L+x)xP(L,q+1,k,x+1). P is the binomial sum of (1/2) rising h times w(L,q,k,h) times x rising k−h.
-/

open Finset
namespace JFAng
noncomputable section
set_option maxHeartbeats 1400000

lemma flipB (n : ℕ) (f : ℕ → ℕ → ℝ) : B n f = B n (fun i j => f j i) := by
  induction n generalizing f with
  | zero => simp
  | succ n e =>
    rw [bs,bs n (fun i j => f j i),e (fun i j => f i (j+1)),e (fun i j => f (i+1) j)]
    ring

lemma inj (n : ℕ) (f : ℕ → ℕ → ℝ) :
    B (n+1) (fun i j => (j:ℝ)*f i j) = (n+1:ℝ)*B n (fun i j => f i (j+1)) := by
  rw [flipB,inc n (fun i j => f j i),flipB n]

lemma flow (n : ℕ) (f g : ℕ → ℕ → ℝ)
    (e : ∀ i j, i+j+1=n → f i (j+1) = g (i+1) j) :
    B n (fun i j => (j:ℝ)*f i j) = B n (fun i j => (i:ℝ)*g i j) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [inj,inc]
    congr 1
    exact bc n (fun i j ij => e i j (by omega))

def P (L q : ℝ) (k : ℕ) (x : ℝ) :=
  B k (fun h j => r (1/2) h*w L q k h*r x j)
def M (L q : ℝ) (k : ℕ) (x : ℝ) :=
  B k (fun h j => (h:ℝ)*(r (1/2) h*w L q k h*r x j))

variable {L q : ℝ} {k : ℕ}
lemma mom (hl : 0<L) (hq : 1≤q) (k : ℕ) (x : ℝ) :
    q*L*P L q k x+(q+k+L+x)*M L q k x = r (x+1/2) k := by
  have v := vand (1/2) x k
  rw [add_comm (1/2:ℝ)] at v
  have e := flow k (fun h j => r (1/2) h*(h+1/2:ℝ)*w L q k (h+1)*r x j)
    (fun h j => (x+j)*(r (1/2) h*w L q k h*r x j))
    (by intros; rw [rl x,rl (1/2)]; ring)
  rw [← v]
  unfold P M
  rw [bm,bm,← ba]
  refine Eq.trans (b :=
    B k (fun h j => (q+h)*(L+h)*(r (1/2) h*w L q k h*r x j))+
    B k (fun h j => (j:ℝ)*(r (1/2) h*(h+1/2:ℝ)*w L q k (h+1)*r x j))) ?_ ?_
  · rw [e,← ba]
    apply bc
    intro h j hj
    have eq : (j:ℝ) = k-(h:ℝ) := by
      rw [← hj,Nat.cast_add]; ring
    rw [eq]
    ring
  rw [← ba]
  apply bc
  intro h j hj
  have eq : (j:ℝ) = k-(h:ℝ) := by
    rw [← hj,Nat.cast_add]; ring
  rw [eq]
  linear_combination r (1/2) h*r x j * back hl hq (show h≤k by omega)

lemma momX (L q : ℝ) (k : ℕ) (x : ℝ) :
    x*P L q k (x+1) = (x+k)*P L q k x-M L q k x := by
  rw [eq_sub_iff_add_eq]
  unfold P M
  rw [bm,bm,← ba]
  apply bc
  intro h j hj
  rw [show (k:ℝ)=h+(j:ℝ) by exact_mod_cast hj.symm]
  linear_combination r (1/2) h*w L q k h*((rf x j).symm.trans (rl x j))

lemma momK (hl : 0<L) (hq : 1≤q) (k : ℕ) (x : ℝ) :
    (L+k+1)*M L q (k+1) x =
      (k+1:ℝ)*(L/2*P L (q+1) k x + (L+x+k+1/2)*M L (q+1) k x) := by
  let u := w L (q+1) k
  have e := flow k (fun h j => r (1/2) (h+1)*u (h+1)*r x j)
    (fun h j => (x+j)*(r (1/2) h*u h*r x j))
    (by intros; rw [rl x]; ring)
  unfold M P
  rw [inc,mul_left_comm,bm k]
  congr 1
  refine Eq.trans (b :=
    B k (fun h j => (j:ℝ)*(r (1/2) (h+1)*u (h+1)*r x j))+
    B k (fun h j => (L+h)*r (1/2) (h+1)*u h*r x j)) ?_ ?_
  · rw [← ba]
    apply bc
    intro h j hj
    have eq : (j:ℝ) = k-(h:ℝ) := by
      rw [← hj,Nat.cast_add]; ring
    rw [eq]
    unfold u
    linear_combination r (1/2) (h+1)*r x j*jacobi_fisher_angular_weight_shift hl hq (show h≤k by omega)
  rw [e,bm k,bm k,← ba,← ba]
  apply bc
  intro h j hj
  unfold u
  rw [rl (1/2),show (k:ℝ)=h+(j:ℝ) by exact_mod_cast hj.symm]
  ring
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_multiplier {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k : ℕ) (x : ℝ) :
    q*(L+k+1)*P L q (k+1) x =
    (q+x)*(x+k+1/2)*(x+k+L)*P L (q+1) k x -
    (x-1/2)*(q+k+1+L+x)*x*P L (q+1) k (x+1) := by
  have e := mom hl hq (k+1) x
  rw [rl (x+1/2),Nat.cast_add,Nat.cast_one] at e
  have f := mom hl (show 1≤q+1 by linarith) k x
  have g := momK hl hq k x
  have z := momX L (q+1) k x
  apply mul_left_cancel₀ hl.ne'
  linear_combination
    (L+k+1)*e - (L+k+1)*(x+k+1/2)*f -
    (q+k+1+L+x)*g + L*(x-1/2)*(q+k+1+L+x)*z
