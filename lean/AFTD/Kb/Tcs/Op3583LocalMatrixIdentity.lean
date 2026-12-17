import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.V

/-!
# op3583_local_matrix_identity

Topic: combinatorics   Node: 38dca3211881

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. Specialize the Jacobi iterates from OP-3727 at a=b=(d−1)/2 to build the angular ladder over the sphere.

After k lowerings, multiplication by [X(1−X)]^k expresses the iterate as a binary quadratic form in the initial Jacobi factor P and X(1−X)P′. The matrix depends on the initial order through only the parity and the parameters of the differential operators. Its polynomial degree is controlled by k.
-/

open Polynomial JF
namespace JFSphere
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

abbrev Row := ℝ[X] × ℝ[X] × ℝ[X]
def val (f : ℝ[X]) (w : Row) : ℝ[X] :=
  w.1*f^2 + 2*w.2.1*f*(σ*derivative f) + w.2.2*(σ*derivative f)^2

def lift (a b m : ℝ) (i : ℕ) (w : Row) : Row :=
  let V := derivative σ - τ a b
  let J := C (m*(m+a+b-1))*σ
  let T := C (i:ℝ)*derivative σ
  (σ*derivative w.1-T*w.1-2*J*w.2.1,
   σ*derivative w.2.1+(V-T)*w.2.1+w.1-J*w.2.2,
   σ*derivative w.2.2+(2*V-T)*w.2.2+2*w.2.1)

def shift (t l : ℝ[X]) (w u v : Row) : Row :=
  (v.1+t*u.1+l*w.1, v.2.1+t*u.2.1+l*w.2.1, v.2.2+t*u.2.2+l*w.2.2)

def mat (a b : ℝ) (p : ℕ) : ℕ → Row
  | 0 => (X^(p%2),0,0)
  | k+1 =>
    let w := mat a b p k
    let A := a+(p%2:ℕ)
    let B := b+1
    let m := ((p/2:ℕ):ℝ)
    let n := (p:ℝ)-k
    let u := lift A B m k w
    shift (τ a b) (C (n*(n+a+b-1))*σ) w u (lift A B m (k+1) u)

def disc (w : Row) : ℝ[X] := w.1*w.2.2-w.2.1^2

lemma lift_val {a b : ℝ} {m : ℕ} {f : ℝ[X]} (hf : Mode a b m f)
    (i : ℕ) (w : Row) :
    val f (lift a b m i w) = σ*derivative (val f w) - C (i:ℝ)*derivative σ*val f w := by
  have e : σ*derivative (σ*derivative f) =
      (derivative σ-τ a b)*(σ*derivative f)-C ((m:ℝ)*(m+a+b-1))*σ*f := by
    have z := hf.eq
    unfold Q L at z
    rw [derivative_mul]
    linear_combination σ * z
  simp only [lift,val,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,
    Nat.cast_ofNat, Nat.reduceSub,pow_one] at *
  rw [show (C (2:ℝ):ℝ[X])=2 by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num]
  linear_combination -(2*w.2.1*f+2*w.2.2*σ*derivative f)*e

lemma lift_rep {a b : ℝ} {m : ℕ} {f : ℝ[X]} (hf : Mode a b m f)
    (i : ℕ) (w : Row) (g : ℝ[X]) (h : val f w=σ^i*g) :
    val f (lift a b m i w) = σ^(i+1)*derivative g := by
  rw [lift_val hf,h,derivative_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow,Nat.add_sub_cancel]
    simp only [pow_succ]
    ring

lemma shift_val (t l : ℝ[X]) (w u v : Row) (f : ℝ[X]) :
    val f (shift t l w u v) = val f v+t*val f u+l*val f w := by
  unfold shift val
  dsimp
  ring

lemma initialMode (a b : ℝ) (p : ℕ) :
    Mode (a+(p%2:ℕ)) (b+1) (p/2)
      (shifted_jacobi_polynomial (p/2) b (a-1+(p%2:ℕ))) := by
  rw [show a-1+↑(p%2:ℕ)=a+↑(p%2:ℕ)-1 by ring]
  exact mode0 _ _ _

end
end JFSphere
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open Polynomial Finset in
theorem op3583_local_matrix_identity (a b : ℝ) (p k : ℕ) :
    let P := shifted_jacobi_polynomial (p/2) b (a-1+(p%2:ℕ))
    JFSphere.val P (JFSphere.mat a b p k) = JF.σ^k*jacobi_fisher_iterate a b p k := by
  intro P
  have eig := JFSphere.initialMode a b p
  induction k with
  | zero =>
    simp [JFSphere.mat,JFSphere.val,jacobi_fisher_iterate,P]
  | succ k ih =>
    have u := JFSphere.lift_rep eig k _ _ ih
    have v := JFSphere.lift_rep eig (k+1) _ _ u
    rw [JFSphere.mat,JFSphere.shift_val,v,u,ih,jacobi_fisher_iterate]
    unfold JF.σ JF.τ
    simp only [pow_succ]
    ring
