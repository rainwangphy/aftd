import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.V

/-!
# jacobi_fisher_mixed_balance

Topic: combinatorics   Node: 45bc3500ae42

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Test the beta identity on the derivative energy density and replace the two nearby energies by eigenvalue times square norm plus their errors. Bound these errors by induction on the total degree.

For positive a,b and a beta weight of positive mass, take a real polynomial with Jacobi eigenvalue −l. For r≥1, a+b+q≤r, l≥64r⁴ the mixed square moments H(i,j) satisfy the displayed quarter-error estimate and both lower ratio bounds through degree q.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1500000
variable {a b l r : ℝ} {W : Func} {f : ℝ[X]} {i j q : ℕ}

lemma tb (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (f : ℝ[X]) (i j : ℕ) (h : a+b+i+j≤r) :
    |T W f i j| ≤ r*H W f i j := by
  have e := pair (beta ha hb w pw i j).1 f
  have s := hs W f i j
  have u := hn ha hb w pw f (i+1) j
  have v := hn ha hb w pw f i (j+1)
  have p := mul_nonneg (show 0≤a+i by positivity) v
  have z := mul_nonneg (show 0≤b+j by positivity) u
  have h1 := mul_nonneg (show 0≤r-(a+i) by linarith [Nat.cast_nonneg (α:=ℝ) j]) v
  have h2 := mul_nonneg (show 0≤r-(b+j) by linarith [Nat.cast_nonneg (α:=ℝ) i]) u
  rw [←s]
  apply abs_le.mpr
  constructor <;> linarith only [p,z,h1,h2,e]

lemma nb (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (e : L a b f= -C l*f) (i j : ℕ) (h : a+b+i+j≤r)
    {Z : ℝ} (pz : 0≤Z) (hx : 0 < i → H W f (i-1) j ≤ Z)
    (hy : 0 < j → H W f i (j-1) ≤ Z) :
    |N W f i j-l*H W f i j| ≤ r^2*Z := by
  have r0 : 0≤r := by linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  rw [jacobi_fisher_mixed_energy (beta ha hb w pw i j).1 e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
  have u : (i:ℝ)*|V W i j (Y*f*derivative f)| ≤ i*(r*Z) := by
    cases i with
    | zero => simp
    | succ i =>
      rw [show V W (i+1) j (Y*f*derivative f) = T W f i j by
        rw [vx,T,show X*(Y*f*derivative f)=σ*f*derivative f by unfold σ Y;ring]]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast at h
      exact (tb ha hb w pw f i j (r:=r) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (hx (by omega)) r0)
  have v : (j:ℝ)*|V W i j (X*f*derivative f)| ≤ j*(r*Z) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [show V W i (j+1) (X*f*derivative f) = T W f i j by
        rw [vy,T,show Y*(X*f*derivative f)=σ*f*derivative f by unfold σ Y;ring]]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast at h
      exact (tb ha hb w pw f i j (r:=r) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (hy (by omega)) r0)
  linarith only [u,v,mul_le_mul_of_nonneg_right (show (i:ℝ)+j≤r by linarith)
    (show 0≤r*Z by positivity)]

lemma combine (i j a b l r x y z u v : ℝ)
    (pr : 0<r) (pz : 0≤z) (pl : 64*r^4≤l)
    (hi : |i+1-a|≤r) (hj : |j+1-b|≤r)
    (eq : (i+1-a)*v-(j+1-b)*u=l*((b+j)*x-(a+i)*y))
    (eu : |u-l*x|≤r^2*(4*r*z)) (ev : |v-l*y|≤r^2*(4*r*z)) :
    |(2*i+1)*y-(2*j+1)*x| ≤ z/4 := by
  have p : 0<l := lt_of_lt_of_le (by positivity) pl
  apply le_of_mul_le_mul_left _ p
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p]
  rw [show l*((2*i+1)*y-(2*j+1)*x) =
      (j+1-b)*(u-l*x)-(i+1-a)*(v-l*y) by linear_combination eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a1 := mul_le_mul hj eu (abs_nonneg _) pr.le
  have a2 := mul_le_mul hi ev (abs_nonneg _) pr.le
  linarith only [a1,a2,mul_le_mul_of_nonneg_right pl pz,
    show 0≤r^4*z by positivity]

lemma spreadH (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (e : L a b f= -C l*f) (i j : ℕ) (ij : a+b+i+j+1 ≤ r) (hr : 1≤r)
    (pl : 64*r^4≤l) (hx : 0 < i → H W f (i-1) j ≤ 4*r*H W f i j)
    (hy : 0 < j → H W f i (j-1) ≤ 4*r*H W f i j) :
    |(2*i+1)*H W f i (j+1)-(2*j+1)*H W f (i+1) j| ≤ H W f i j/4 := by
  have p := hn ha hb w pw f i j
  have s : H W f i j≤4*r*H W f i j := by nlinarith
  have hi := Nat.cast_nonneg (α:=ℝ) i
  have hj := Nat.cast_nonneg (α:=ℝ) j
  have a1 : |(i:ℝ)+1-a|≤r := by rw [abs_le];constructor <;> linarith
  have a2 : |(j:ℝ)+1-b|≤r := by rw [abs_le];constructor <;> linarith
  apply combine _ _ a b l r _ _ _ (N W f (i+1) j) (N W f i (j+1)) (by linarith) p pl a1 a2
  · have h := (beta ha hb w pw i j).1
    rw [vir h e,←pair h]; ring
  · apply nb ha hb w pw e _ _ (by push_cast;linarith) (p.trans s)
    · intro; simpa using s
    intro h
    exact (le_of_add_le_of_nonneg_left (le_of_eq (hs W f i (j-1)))
      (hn ha hb w pw f i (j-1+1))).trans (hy h)
  apply nb ha hb w pw e _ _ (by push_cast;linarith) (p.trans s)
  · intro h
    exact (le_of_add_le_of_nonneg_right (le_of_eq (hs W f (i-1) j))
      (hn ha hb w pw f (i-1+1) j)).trans (hx h)
  intro; simpa using s

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_balance {a b l r : ℝ} {W : Func} {f : ℝ[X]} (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (e : L a b f= -C l*f) (q : ℕ) (h : a+b+q≤r) (hr : 1≤r) (pl : 64*r^4≤l)
    (i j : ℕ) (ij : i+j<q) :
    |(2*i+1)*JFLate.H W f i (j+1)-(2*j+1)*JFLate.H W f (i+1) j| ≤ JFLate.H W f i j/4 ∧
    ((i:ℝ)+1)*JFLate.H W f i j ≤ 4*q*JFLate.H W f (i+1) j ∧
    ((j:ℝ)+1)*JFLate.H W f i j ≤ 4*q*JFLate.H W f i (j+1) := by
  have iq : (i:ℝ)+j+1≤q := by exact_mod_cast ij
  have hq : (q:ℝ)≤r := by linarith
  have hx : 0 < i → JFLate.H W f (i-1) j ≤ 4*r*JFLate.H W f i j := by
    intro l'
    have t := (jacobi_fisher_mixed_balance ha hb w pw e q h hr pl (i-1) j (by omega)).2.1
    rw [Nat.sub_add_cancel l'] at t
    exact le_trans (le_mul_of_one_le_left (JFLate.hn ha hb w pw f _ _) (by simp)) (t.trans
      (mul_le_mul_of_nonneg_right (by linarith) (JFLate.hn ha hb w pw f _ _)))
  have hy : 0 < j → JFLate.H W f i (j-1) ≤ 4*r*JFLate.H W f i j := by
    intro l'
    have t := (jacobi_fisher_mixed_balance ha hb w pw e q h hr pl i (j-1) (by omega)).2.2
    rw [Nat.sub_add_cancel l'] at t
    exact le_trans (le_mul_of_one_le_left (JFLate.hn ha hb w pw f _ _) (by simp)) (t.trans
      (mul_le_mul_of_nonneg_right (by linarith) (JFLate.hn ha hb w pw f _ _)))
  have z := JFLate.spreadH ha hb w pw e i j (by linarith) hr pl hx hy
  refine ⟨z,?_⟩
  have u := JFLate.hs W f i j
  have v := JFLate.hn ha hb w pw f i j
  obtain ⟨s,t⟩ := abs_le.mp z
  have x := mul_le_mul_of_nonneg_right iq (JFLate.hn ha hb w pw f (i+1) j)
  have y := mul_le_mul_of_nonneg_right iq (JFLate.hn ha hb w pw f i (j+1))
  constructor
  · linarith only [x,t,v,congrArg (fun z => (2*(i:ℝ)+1)*z) u,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) v]
  linarith only [y,s,v,congrArg (fun z => (2*(j:ℝ)+1)*z) u,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) v]
termination_by i+j
decreasing_by all_goals omega
