import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_mixed_energy

Topic: combinatorics   Node: dac57d46f148

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Use algebraic integration by parts after tilting the weight. The two terms are the difference of the drifts of the two operators.

Let f have Jacobi eigenvalue −l at a,b. Under the weight W tilted by X^i(1−X)^j satisfying the beta integration identity at a+i,b+j, the derivative energy minus l times the square norm equals the displayed two mixed derivative terms.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1600000
variable {a b : ℝ} {W : Func}
lemma constTwo : (C (2:ℝ):ℝ[X])=2 := by
  rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num
lemma top (ha : 0<a) (hb : 0<b) (n : ℕ) :
    ∃ f : ℝ[X], Mode a b n f ∧ f.coeff n ≠ 0 := by
  let f := shifted_jacobi_polynomial n (b-1) (a-1)
  have m : Mode a b n f := by
    have e := mode0 a (b-1) n
    rwa [sub_add_cancel] at e
  have c (j : ℕ) (h : j≤n) : 0<Ring.choose ((n:ℝ)+(b-1)) j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ch (y : ℝ) (r : ℕ) :
          Ring.choose y (r+1) * ((r:ℝ)+1) = Ring.choose y r * (y-r) := by
        rw [Ring.choose_eq_smul,Ring.choose_eq_smul,descPochhammer_succ_right,smeval_mul]
        simp [smeval_sub,smeval_X,smeval_natCast,Nat.factorial_succ]
        field_simp
      have h' : (j:ℝ)+1 ≤ n := by exact_mod_cast h
      apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (j:ℝ)+1)
      rw [ch]
      exact mul_pos (ih (by omega)) (by linarith)
  have nz : f ≠ 0 := by
    have e : f.eval 1 = Ring.choose ((n:ℝ)+(b-1)) n := by
      unfold f shifted_jacobi_polynomial
      rw [eval_finsetSum,sum_eq_single 0]
      · simp
      · intro i _ ne; simp [zero_pow ne]
      simp
    intro z
    rw [z,eval_zero] at e
    exact (c n le_rfl).ne e
  refine ⟨f,m,?_⟩
  have z : f.natDegree=n := by
    refine le_antisymm m.deg (le_of_not_gt ?_)
    intro l
    let j := f.natDegree
    have s := JacobiFirstIterate.coeff_rec f a (a+b) ((n:ℝ)*(n+a+b-1)) m.eq j
    rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < j+1 by unfold j;omega),
      mul_zero,eq_comm,mul_eq_zero] at s
    have u : (j:ℝ)+1≤n := by exact_mod_cast l
    have v : (0:ℝ) ≤ j := by positivity
    have w := mul_pos (show 0<(n:ℝ)-j by linarith)
        (show 0<(n:ℝ)+j+a+b-1 by linarith)
    rcases s with s|s
    · linarith
    exact leadingCoeff_ne_zero.mpr nz s
  rw [←z]
  exact leadingCoeff_ne_zero.mpr nz

lemma square (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (f : ℝ[X]) : 0 ≤ W (f^2) := by
  suffices all : ∀ (n : ℕ) (g : ℝ[X]), g.natDegree≤n → 0 ≤ W (g^2) from
    all _ f le_rfl
  intro n
  induction n with
  | zero =>
    intro g dg
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dg),←map_pow,
      ←mul_one (C _),cmul]
    positivity
  | succ n ih =>
    intro g dg
    obtain ⟨u,m,p⟩ := top ha hb (n+1)
    let c := g.coeff (n+1)/u.coeff (n+1)
    let r := g-C c*u
    have eq : r.coeff (n+1)=0 := by
      simp [r,c,coeff_C_mul,p]
    have d : r.natDegree≤n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rcases (show n+1 ≤ j by omega).eq_or_lt with l|l
      · rwa [←l]
      exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le g (C c*u)).trans_lt
        (max_lt (dg.trans_lt l) ((natDegree_C_mul_le c u).trans_lt (m.deg.trans_lt l))))
    have z := orth w ha hb _ _ m.eig r
      (fun j hj => coeff_eq_zero_of_natDegree_lt (d.trans_lt (by omega)))
    have e : g^2=r^2+C (2*c)*(u*r)+C (c^2)*(u*u) := by
      unfold r
      simp only [map_mul,map_ofNat,map_pow]
      ring
    rw [e,map_add,map_add,cmul,cmul,z,mul_zero,add_zero]
    exact add_nonneg (ih r d) (mul_nonneg (sq_nonneg c)
      (diag ha hb w pw m m (mul_self_nonneg _)))

def Y : ℝ[X] := 1-X
def wt (i j : ℕ) : ℝ[X] := X^i*Y^j
def V (W : Func) (i j : ℕ) := tilt W (wt i j)
def H (W : Func) (f : ℝ[X]) (i j : ℕ) := V W i j (f^2)
def T (W : Func) (f : ℝ[X]) (i j : ℕ) := V W i j (σ*f*derivative f)
def N (W : Func) (f : ℝ[X]) (i j : ℕ) := V W i j (σ*derivative f*derivative f)

lemma v0 (W : Func) (f : ℝ[X]) : V W 0 0 f = W f := by simp [V,wt]
lemma vx (W : Func) (i j : ℕ) (f : ℝ[X]) : V W (i+1) j f=V W i j (X*f) := by
  simp [V,wt,pow_succ,mul_assoc,mul_left_comm,mul_comm]
lemma vy (W : Func) (i j : ℕ) (f : ℝ[X]) : V W i (j+1) f=V W i j (Y*f) := by
  simp [V,wt,pow_succ,mul_assoc]
lemma split (W : Func) (i j : ℕ) (f : ℝ[X]) :
    V W (i+1) j f+V W i (j+1) f=V W i j f := by
  rw [vx,vy,←map_add,←add_mul,Y,add_sub_cancel,one_mul]

lemma beta (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1) (i j : ℕ) :
    good (V W i j) (a+i) (b+j) ∧ 0<V W i j 1 := by
  induction i with
  | zero =>
    simpa only [good,Nat.cast_zero,add_zero,V,wt,Y,pow_zero,one_mul,tilt_app] using
      And.intro (w.right j) (w.right_pos ha hb pw j)
  | succ i ih =>
    have t := ih.1.x
    have m := ih.1.mean
    have z : 0<V W i j X := pos_of_mul_pos_right
      (m.symm ▸ mul_pos (by positivity) ih.2) (by positivity : 0 ≤ a+i+(b+j))
    simpa only [good,tilt_app,vx,mul_one,Nat.cast_succ,add_assoc] using And.intro t z
variable {f : ℝ[X]} {i j : ℕ}
lemma hn (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1) (f : ℝ[X]) (i j : ℕ) :
    0≤H W f i j := by
  obtain ⟨h,p⟩ := beta ha hb w pw i j
  exact square (by positivity) (by positivity) h p f

lemma hs (W : Func) (f : ℝ[X]) (i j : ℕ) :
    H W f (i+1) j + H W f i (j+1) = H W f i j := split W i j _

lemma pair (w : good (V W i j) (a+i) (b+j)) (f : ℝ[X]) :
    2*T W f i j=(b+j)*H W f (i+1) j-(a+i)*H W f i (j+1) := by
  have e := w (f^2)
  rw [show σ*derivative (f^2)+τ (a+i) (b+j)*f^2 =
      C 2*(σ*f*derivative f)+C (a+i)*(Y*f^2)-C (b+j)*(X*f^2) by
        simp [τ,Y,sq,derivative_mul,constTwo];ring,map_sub,map_add,cmul,cmul,cmul] at e
  unfold H T
  rw [vx,vy]
  linarith

lemma vir {l : ℝ} (w : good (V W i j) (a+i) (b+j))
    (e : L a b f= -C l*f) :
    ((i:ℝ)+1-a)*N W f i (j+1)-((j:ℝ)+1-b)*N W f (i+1) j =
    2*l*T W f i j := by
  have z := w (σ*derivative f*derivative f)
  have p : σ*derivative (σ*derivative f*derivative f)+τ (a+i) (b+j)*(σ*derivative f*derivative f) =
      C (↑i+1-a)*(Y*(σ*derivative f*derivative f))-
      C (↑j+1-b)*(X*(σ*derivative f*derivative f))-
      C (2*l)*(σ*f*derivative f) := by
    simp [σ,Y,τ,derivative_mul,constTwo]
    simp [L,σ,τ] at e
    linear_combination (2*(X*(1-X))*derivative f)*e
  rw [p,map_sub,map_sub,cmul,cmul,cmul,sub_eq_zero] at z
  unfold N T
  rw [vx,vy]
  exact z

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_energy {a b : ℝ} {W : Func} {f : ℝ[X]} {i j : ℕ} {l : ℝ} (w : good (JFLate.V W i j) (a+i) (b+j))
    (e : L a b f= -C l*f) :
    JFLate.N W f i j-l*JFLate.H W f i j =
    - (i:ℝ)*JFLate.V W i j (JFLate.Y*f*derivative f)+(j:ℝ)*JFLate.V W i j (X*f*derivative f) := by
  have z := w.parts f f
  have u : L (a+i) (b+j) f*f = -C l*f^2+
      C (i:ℝ)*(JFLate.Y*f*derivative f)-C (j:ℝ)*(X*f*derivative f) := by
    simp [L,τ,JFLate.Y] at e ⊢
    linear_combination f*e
  rw [u,map_sub,map_add,neg_mul,map_neg,cmul,cmul,cmul] at z
  unfold JFLate.N JFLate.H
  linarith
