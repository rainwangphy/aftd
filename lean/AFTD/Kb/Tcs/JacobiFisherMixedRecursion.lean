import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.JacobiFisherMixedBalance
import AFTD.Kb.Tcs.JacobiFisherMixedRegularity
import AFTD.Kb.Tcs.JacobiFisherMixedStart
import AFTD.Kb.Tcs.JacobiFisherMixedBounds
import AFTD.Kb.Tcs.V

/-!
# jacobi_fisher_mixed_recursion

Topic: combinatorics   Node: 4b5455bfd54c

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Integrate one homogeneous derivative by parts against the beta identity, then cancel the shifted falling products.

For positive a,b, p≥0 and a beta weight of positive mass, the mixed derivative pairings of any polynomial homogenized at p, divided by the falling product from p+a+b+i+j−1, satisfy the two subtraction recurrences Chain starting at its mixed moments.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1400000

def U (n : ℝ) (f : ℝ[X]) := C n*f+Y*derivative f
def left (p : ℝ) (f : ℝ[X]) : ℕ → ℝ[X]
  | 0 => f
  | i+1 => U (p-i) (left p f i)
def mix (p : ℝ) (f : ℝ[X]) (i : ℕ) : ℕ → ℝ[X]
  | 0 => left p f i
  | j+1 => R (p-i-j) (mix p f i j)
lemma mR (p : ℝ) (f : ℝ[X]) (i j : ℕ) :
    mix p f i (j+1) = R (p-i-j) (mix p f i j) := rfl
lemma mU (p : ℝ) (f : ℝ[X]) (i j : ℕ) :
    mix p f (i+1) j = U (p-i-j) (mix p f i j) := by
  induction j with
  | zero => simp [mix,left]
  | succ j e =>
    rw [mR,mR p f i j,e]
    have t (n : ℝ) (g : ℝ[X]) : R (n-1) (U n g)=U (n-1) (R n g) := by
      simp [R,U,Y,derivative_mul]; ring
    push_cast
    rw [show p-(↑i+1)-↑j=p-i-j-1 by ring,show p-↑i-(↑j+1)=p-i-j-1 by ring,t]

lemma upass (a b n : ℝ) (f : ℝ[X]) :
    U (n-1) (Q a b n f)=Q (a+1) b (n-1) (U n f) := by
  simp [U,Y,Q,L,σ,τ,derivative_mul]
  ring

lemma mpass (a b n : ℝ) (f : ℝ[X]) (i j : ℕ) :
    mix (n-1) (Q a b n f) i j = Q (a+i) (b+j) (n-i-j) (mix n f i j) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero]
    induction i with
    | zero => simp [mix,left]
    | succ i e =>
      rw [mU,mU n f i 0,e]
      push_cast
      rw [sub_zero,sub_zero,show n-1-↑i=n-i-1 by ring,upass,add_assoc,sub_sub]
  | succ j e =>
    rw [mR,mR n f i j,e,show n-1-↑i-↑j=n-i-j-1 by ring,commute]
    push_cast
    rw [add_assoc,sub_sub]

lemma mdeg (n : ℕ) (f : ℝ[X]) (hf : f.natDegree≤n) (i j : ℕ) (l : i+j≤n) :
    (mix n f i j).natDegree ≤ n-(i+j) := by
  induction j with
  | zero =>
    induction i with
    | zero => simpa [mix,left]
    | succ i e =>
      have p := e (by omega)
      rw [mU, Nat.cast_zero,sub_zero]
      have t : n-(i+0)=(n-(i+1+0))+1 := by omega
      rw [t] at p
      rw [show (n:ℝ)-i=↑(n-(i+1+0):ℕ)+1 by
        rw [Nat.cast_sub (by omega : i+1+0≤n)];push_cast;ring]
      have h (a : ℝ) (g : ℝ[X]) : U a g=R a g+derivative g := by unfold U R Y; ring
      rw [h]
      exact natDegree_add_le _ _ |>.trans
        (max_le (Rdeg p) ((natDegree_derivative_le _).trans (by omega)))
  | succ j e =>
    rw [mR,show (n:ℝ)-↑i-↑j=↑(n-(i+(j+1)):ℕ)+1 by
      rw [Nat.cast_sub (by omega : i+(j+1)≤n)];push_cast;ring]
    exact Rdeg ((e (by omega)).trans (by omega))

def den : ℕ → ℝ → ℝ
  | 0, _ => 1
  | u+1, d => (d-1)*den u (d-1)
lemma d1 (h : ℕ) (d : ℝ) : den (h+1) (d+1)=d*den h d := by
  rw [den,add_sub_cancel_right]
lemma d2 (h : ℕ) (d : ℝ) : den (h+1) (d+1)=(d-h)*den h (d+1) := by
  induction h generalizing d with
  | zero => simp [den]
  | succ h e =>
    rw [d1,d1,show den (h+1) d=(d-1-h)*den h d by simpa using e (d-1)]
    push_cast;ring
lemma dpos {z : ℝ} (n : ℕ) (p : n<z) : 0<den n z := by
  induction n generalizing z with
  | zero => simp [den]
  | succ n e =>
    rw [den]
    push_cast at p
    exact mul_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (e (by linarith))

def scaled (W : Func) (a b p : ℝ) (f : ℝ[X]) (u v i j : ℕ) :=
    V W i j (mix p f u v)/den (u+v) (p+a+b+i+j)

lemma intU (a b n : ℝ) (W : Func) (i j : ℕ) (h : good (V W i j) (a+i) (b+j))
    (f : ℝ[X]) :
    V W (i+1) j (U n f)=(n+a+b+i+j)*V W (i+1) j f-(a+i)*V W i j f := by
  rw [vx,vx,show X*U n f=C (n+a+b+i+j)*(X*f)-C (a+i)*f+
    (σ*derivative f+τ (a+i) (b+j)*f) by simp [U,σ,Y,τ];ring,
    map_add,map_sub,cmul,cmul,h f,add_zero]
lemma intR (a b n : ℝ) (W : Func) (i j : ℕ) (h : good (V W i j) (a+i) (b+j))
    (f : ℝ[X]) :
    V W i (j+1) (R n f)=(n+a+b+i+j)*V W i (j+1) f-(b+j)*V W i j f := by
  rw [vy,vy,show Y*R n f=C (n+a+b+i+j)*(Y*f)-C (b+j)*f-
    (σ*derivative f+τ (a+i) (b+j)*f) by simp [R,σ,Y,τ];ring,
    map_sub,map_sub,cmul,cmul,h f,sub_zero]
lemma divide (d s u v : ℝ) (n : ℕ) (p : n<d) :
    ((d-n)*u-s*v)/den (n+1) (d+1)=
      u/den n (d+1)-s/d*(v/den n d) := by
  have a : 0<d := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have b : 0<d-n := by linarith
  have z := dpos n p
  have t : den n (d+1) = d*den n d/(d-n) := by
    rw [eq_div_iff b.ne',mul_comm,←d2,d1]
  rw [d1,t]
  field_simp
  <;> ring

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_recursion (a b p : ℝ) (W : Func) (ha : 0<a) (hb : 0<b) (hp : 0≤p)
    (w : good W a b) (pw : 0<W 1) (f : ℝ[X]) :
    JFLate.Chain a b (p+a+b) (fun i j => JFLate.V W i j f) (JFLate.scaled W a b p f) := by
  constructor
  · intros; simp [JFLate.scaled,JFLate.mix,JFLate.left,JFLate.den]
  · intro u i j ui
    unfold JFLate.scaled
    rw [JFLate.mU,JFLate.intU _ _ _ _ _ _ (JFLate.beta ha hb w pw i j).1]
    simp only [Nat.cast_zero,sub_zero,Nat.add_zero,Nat.cast_succ]
    rw [show p+a+b+(↑i+1)+↑j=p+a+b+i+j+1 by ring,
      show p-↑u+a+b+↑i+↑j=p+a+b+i+j-u by ring]
    exact JFLate.divide _ _ _ _ _ (by
      have : (u:ℝ) ≤ i := by exact_mod_cast ui
      linarith [Nat.cast_nonneg (α:=ℝ) j])
  intro u v i j ui vj
  unfold JFLate.scaled
  rw [JFLate.mR,JFLate.intR _ _ _ _ _ _ (JFLate.beta ha hb w pw i j).1]
  rw [Nat.cast_succ,←add_assoc (p+a+b+i) (↑j) 1,
    show p-↑u-↑v+a+b+↑i+↑j=p+a+b+i+j-↑(u+v:ℕ) by push_cast;ring]
  exact JFLate.divide _ _ _ _ _ (by
    push_cast
    have : (u:ℝ) ≤ i := by exact_mod_cast ui
    have : (v:ℝ) ≤ j := by exact_mod_cast vj
    linarith)
