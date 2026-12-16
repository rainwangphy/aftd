import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# jacobi_fisher_harmonic_split

Topic: combinatorics   Node: 2c365e74f174

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Separate both coordinates in the homogeneous product rule. Complete a square with weight i/(a+i−1), taken as zero for i=0, and do the same in the other coordinate. The factors satisfy the shifted Jacobi equations by commutation.

For a,b≥1/2 let Q be the degree lowering Jacobi operator. If Q at a+i,b+j and real degree m kills f, then Q at a,b and degree 2m+i+j applied to X^i(1−X)^j f² is the displayed sum of four weighted squares with the two indices changed by one.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1350000
@[local simp] lemma constTwo : (C (2:ℝ):ℝ[X])=2 := by
  rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num
def Y : ℝ[X] := 1-X
def U (m : ℝ) (f : ℝ[X]) := C m*f+Y*derivative f

lemma qx (a b m : ℝ) (f : ℝ[X]) :
    Q a b (m+1) (X*f)=X*Q (a+2) b m f+C a*f := by
  simp [Q,L,σ,τ,derivative_mul];ring
lemma qy (a b m : ℝ) (f : ℝ[X]) :
    Q a b (m+1) (Y*f)=Y*Q a (b+2) m f+C b*f := by
  simp [Q,L,σ,τ,Y,derivative_mul];ring

lemma qpow (a b m : ℝ) (f : ℝ[X]) (i j : ℕ) :
    Q a b (m+i+j) (X^i*Y^j*f)=
    X^i*Y^j*Q (a+2*i) (b+2*j) m f +
    C (i*(a+i-1))*(X^(i-1)*Y^j*f)+C (j*(b+j-1))*(X^i*Y^(j-1)*f) := by
  induction i generalizing a with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,map_zero,pow_zero,one_mul]
    induction j generalizing b with
    | zero => simp
    | succ j h =>
      rw [Nat.cast_succ,←add_assoc,pow_succ',mul_assoc,qy,h]
      cases j <;> simp [pow_succ] <;> ring
  | succ i h =>
    rw [Nat.cast_succ,show m+(↑i+1)+↑j=m+i+j+1 by ring,pow_succ' X,mul_assoc X (X^i),mul_assoc X (X^i*Y^j),qx,h]
    cases i <;> simp [pow_succ] <;> ring

lemma qsquare (a b i j m : ℝ) (f : ℝ[X]) (e : Q (a+i) (b+j) m f=0) :
    Q (a+2*i) (b+2*j) (2*m) (f^2) =
    2*X*U m f^2+2*Y*R m f^2+C (2*i)*f*U m f+C (2*j)*f*R m f := by
  simp [Q,L,σ,τ,sq,U,R,Y,derivative_mul] at e ⊢
  linear_combination 2*f*e

def w (a : ℝ) (i : ℕ) := (i:ℝ)/(a+i-1)
lemma wle {a : ℝ} (ha : 1/2≤a) (i : ℕ) : 0≤w a i ∧ w a i ≤ 2 := by
  cases i with
  | zero => simp [w]
  | succ i =>
    have u := Nat.cast_nonneg (α:=ℝ) i
    unfold w
    rw [Nat.cast_succ]
    have p : 0<a+(↑i+1)-1 := by linarith
    rw [div_le_iff₀ p]
    exact ⟨div_nonneg (by positivity) p.le,by linarith⟩
lemma split (a : ℝ) (ha : 1/2≤a) (i : ℕ) (z f g : ℝ[X]) :
    z^i*(2*z*g^2+C (2*(i:ℝ))*f*g)+C (i*(a+i-1))*(z^(i-1)*f^2)=
      C (2-w a i)*(z^(i+1)*g^2)+C (w a i)*(z^(i-1)*(z*g+C (a+i-1)*f)^2) := by
  cases i with
  | zero => simp [w];ring
  | succ i =>
    have e : C (w a (i+1))*C (a+↑(i+1:ℕ)-1)=(C (↑(i+1:ℕ):ℝ):ℝ[X]) := by
      rw [←map_mul,w,div_mul_cancel₀ _ (by
        push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i])]
    simp only [Nat.add_sub_cancel,pow_succ,map_sub (C (R:=ℝ)) 2,constTwo,
      map_mul,map_natCast] at e ⊢
    linear_combination -(z^i*(2*z*f*g+C (a+↑(i+1:ℕ)-1)*f^2))*e

def term (i j : ℕ) (f : ℝ[X]) := X^i*Y^j*f^2
lemma ucomm (a b m : ℝ) (f : ℝ[X]) :
    U (m-1) (Q a b m f)=Q (a+1) b (m-1) (U m f) := by
  simp [Q,U,Y,L,σ,τ,derivative_mul];ring
lemma xcomm (a b m : ℝ) (f : ℝ[X]) :
    Q a b m (X*U m f+C a*f)= X*U (m-1) (Q (a+1) b m f)+C a*Q (a+1) b m f := by
  simp [Q,U,Y,L,σ,τ,derivative_mul];ring
lemma ycomm (a b m : ℝ) (f : ℝ[X]) :
    Q a b m (Y*R m f+C b*f)= Y*R (m-1) (Q a (b+1) m f)+C b*Q a (b+1) m f := by
  simp [Q,R,Y,L,σ,τ,derivative_mul];ring
end
end JFWing
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_harmonic_split (a b : ℝ) (ha : 1/2≤a) (hb : 1/2≤b) (i j : ℕ) (m : ℝ) (f : ℝ[X])
    (e : Q (a+i) (b+j) m f=0) :
    Q a b (2*m+i+j) (JFWing.term i j f)=
      C (2-JFWing.w a i)*JFWing.term (i+1) j (JFWing.U m f)+
      C (JFWing.w a i)*JFWing.term (i-1) j (X*JFWing.U m f+C (a+i-1)*f)+
      C (2-JFWing.w b j)*JFWing.term i (j+1) (R m f)+
      C (JFWing.w b j)*JFWing.term i (j-1) (JFWing.Y*R m f+C (b+j-1)*f) := by
  unfold JFWing.term
  rw [JFWing.qpow,JFWing.qsquare _ _ _ _ _ _ e]
  linear_combination JFWing.Y^j*(JFWing.split a ha i X f (JFWing.U m f))+X^i*(JFWing.split b hb j JFWing.Y f (R m f))
