import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainUpperEdgeDualEstimates
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleSignedReproducingPolynomialStability
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_component_first_variations

Topic: classical_mechanics   Node: f10755c0374c

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let V and W be spectral data for free chains on n+1 sites with squared frequency lists x,y starting at zero, masses m,M and stiffnesses k,K respectively. Assume c,T>0, a,e≥0 and that weights z on x agree through degree n in moments with c times the endpoint weights of W on y. Assume 0≤xⱼ<4T, kᵢ≤T mⱼ for all i,j. With w=V.p assume wⱼ≤2zⱼ, (zⱼ−wⱼ)²T≤a wⱼ² xⱼ and (zⱼ−wⱼ)²(4T−xⱼ)≤e²wⱼ²xⱼ for all j. For each i from 0 to n−1, if 2i≤n then |Mᵢ/c−mᵢ|≤(e+2a)mᵢ, and if 2i+1≤n then |Kᵢ/c−kᵢ|≤(e+48a)kᵢ.
-/

namespace CradleCompare
open Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x y w z h m M : Vec n} {k K : Fin n → ℝ}
  {c T a b : ℝ} {V : Spectral x m k} {W : Spectral y M K}

structure Couple (V : Spectral x m k) (W : Spectral y M K) (z h : Vec n) (c : ℝ) : Prop where
  x0 : x 0 = 0
  y0 : y 0 = 0
  pc : 0 < c
  mom : moments n x z y (wf W c)
  ph : ∀ j, 0 ≤ h j
  lo : ∀ j, V.p j ≤ 2*z j
  sq : ∀ j, (V.p j - z j)^2 ≤ V.p j * h j


theorem product {d : ℕ} (mom : moments n x z y w) (f g : ℝ[X])
    (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d) (dd : 2*d ≤ n) :
    ∑ j, z j*f.eval (x j)*g.eval (x j) = ∑ j, w j*f.eval (y j)*g.eval (y j) := by
  have r := mom (f*g) ((natDegree_mul_le).trans (by omega))
  simpa only [eval_mul,mul_assoc] using r

theorem prefix_poly (V : Spectral x m k) (i : Fin n) (h0 : x 0 = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ i.val ∧ (∀ j, p.eval (x j) = F V i j) ∧
      p.eval 0 = mass m i := by
  obtain ⟨p,d,t⟩ := CradleScale.rows V
  let A := ∑ l ∈ pre i.castSucc, C (m l)*p l
  have u (j) : A.eval (x j) = F V i j := by
    unfold A CradleScale.F
    rw [eval_finsetSum]
    exact sum_congr rfl fun l _ => by simp [t]
  have da : A.natDegree ≤ i.val := natDegree_sum_le_of_forall_le _ _ fun l h =>
    (natDegree_C_mul_le _ _).trans ((d l).trans ((CradleScale.mem _ _).mp h))
  exact ⟨A,da,u,by rw [←h0,u];simp [CradleScale.F,mass,V.dc]⟩

theorem flux_sq (V : Spectral x m k) (i : Fin n) :
    ∑ j, V.p j*x j*(F V i j)^2 = k i := by
  calc
    _ = k i*((∑ j, V.p j*V.v i.castSucc j*F V i j) -
        ∑ j, V.p j*V.v i.succ j*F V i j) := by
      rw [←sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      linear_combination V.p j*F V i j*flux V i j
    _ = _ := by
      rw [Fdot,Fdot,if_pos le_rfl,if_neg Fin.castSucc_lt_succ.not_ge];ring

variable (u : Couple V W z h c)
include u

theorem target (i : Fin n) (half : 2*i.val ≤ n) :
    ∃ P : ℝ[X], P.natDegree ≤ i.val ∧ P.eval 0=mass M i / c ∧
      (∀ f : ℝ[X], f.natDegree ≤ i.val →
        (∑ j, z j * f.eval (x j) * P.eval (x j)) = f.eval 0) ∧
      (2*i.val+1 ≤ n → (∑ j, z j*x j*P.eval (x j)^2) = K i / c) := by
  obtain ⟨Q,dq,evalq,zero⟩ := prefix_poly W i u.y0
  let P := C c⁻¹ * Q
  have dp : P.natDegree ≤ i.val := (natDegree_C_mul_le _ _).trans dq
  have pc := u.pc
  have tv (j) : P.eval (y j)=c⁻¹ * F W i j := by simp [P,evalq]
  refine ⟨P,dp,by simp [P,zero,div_eq_mul_inv,mul_comm],?_,?_⟩
  · intro f df
    rw [product u.mom f P df dp half,←CradleEdge.represents W i f df]
    exact sum_congr rfl fun j _ => by rw [tv,wf];field_simp
  intro hs
  have dg : (X * (P*P)).natDegree ≤ n :=
    natDegree_mul_le.trans (by rw [natDegree_X]; have h1 := natDegree_mul_le (p := P) (q := P); omega)
  calc
    _ = ∑ j, z j* (X*(P*P)).eval (x j) := by
      exact sum_congr rfl fun j _ => by simp only [eval_mul,eval_X];ring
    _ = _ := u.mom (X*(P*P)) dg
    _ = K i / c := by
      rw [←flux_sq W i,sum_div]
      exact sum_congr rfl fun j _ => by simp only [eval_mul,eval_X,tv,wf];field_simp

theorem error (i : Fin n) (P : ℝ[X]) (dp : P.natDegree ≤ i.val)
    (rep : ∀ f : ℝ[X], f.natDegree ≤ i.val →
       (∑ j, z j*f.eval (x j)*P.eval (x j)) = f.eval 0) :
    let D := fun j => P.eval (x j)-F V i j
    0 ≤ E z D ∧ E z D ≤ 2*E h (F V i) ∧ E V.p D ≤ 4*E h (F V i) ∧
    P.eval 0 - mass m i = (∑ j, (V.p j-z j)*(F V i j)^2) + E z D := by
  intro D
  obtain ⟨Q,dq,evq,zero⟩ := prefix_poly V i u.x0
  have a1 := rep P dp
  have a2 := rep Q dq
  have a3 := CradleEdge.represents V i P dp
  have a4 := CradleEdge.represents V i Q dq
  simp only [evq,zero] at a2 a4
  have r : (∑ j, (V.p j-z j)*F V i j*D j) = E z D := by
    calc
      _ = E z D + (∑ j, V.p j*P.eval (x j)*F V i j) -
          (∑ j, V.p j*F V i j*F V i j) -
          (∑ j, z j*P.eval (x j)*P.eval (x j)) +
          (∑ j, z j*F V i j*P.eval (x j)) := by
        rw [E,←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
        exact sum_congr rfl fun j _ => by unfold D; ring
      _ = _ := by rw [a1,a2,a3,a4];ring
  have pz (j) : 0 ≤ z j := by linarith [u.lo j,V.pp j]
  have pos := CradleScale.ep pz D
  have mix := CradleEdge.mixed (fun j => (V.pp j).le) u.ph u.sq (F V i) D
  have hh := CradleScale.ep u.ph (F V i)
  rw [r,sq_abs] at mix
  have ec1 := ec u.lo D
  have t := mix.trans (mul_le_mul_of_nonneg_left ec1 hh)
  have bd : E z D ≤ 2*E h (F V i) := by nlinarith only [t,pos,hh]
  refine ⟨pos,bd,by linarith only [bd,ec1],?_⟩
  calc
    _ = (∑ j, z j*P.eval (x j)*P.eval (x j)) - 2*(∑ j, z j*F V i j*P.eval (x j)) +
        ∑ j, V.p j*F V i j*F V i j := by rw [a1,a2,a4];ring
    _ = _ := by
      rw [E,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl fun j _ => by unfold D;ring

theorem spring (i : Fin n) (half : 2*i.val+1 ≤ n)
    (pm : 0 < T) (edge : ∀ j, 0 ≤ x j ∧ x j ≤ 4*T)
    (pe : 0 ≤ a)
    (fk : E h (F V i) ≤ a*(k i/T))
    (nv : E h (V.v i.succ) ≤ a*(T/k i)) :
    |K i/c-k i + k i * (∑ j, (z j-V.p j)*F V i j*(V.v i.castSucc j+V.v i.succ j))|
      ≤ 12*a*k i := by
  obtain ⟨P,dp,_,rep,en⟩ := target u i (by omega)
  let D := fun j => P.eval (x j)-F V i j
  obtain ⟨_,h1,h2,_⟩ := error u i P dp rep
  change E z D ≤ _ at h1
  change E V.p D ≤ _ at h2
  have pk := V.hk i
  have q (j) : 0 ≤ z j := by linarith only [V.pp j,u.lo j]
  have mx : |∑ j, (V.p j-z j)*V.v i.succ j*D j| ≤ 2*a := by
    have r := CradleEdge.mixed (fun j => (V.pp j).le) u.ph u.sq (V.v i.succ) D
    have g := r.trans (mul_le_mul nv (h2.trans (mul_le_mul_of_nonneg_left fk (by norm_num)))
      (CradleScale.ep (fun j => (V.pp j).le) _) (by positivity))
    rw [show a*(T/k i)*(4*(a*(k i/T)))=4*a^2 by field_simp] at g
    nlinarith only [g,pe]
  have pos : 0 ≤ ∑ j, z j*x j*D j^2 := sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (q j) (edge j).1) (sq_nonneg _)
  have high : ∑ j, z j*x j*D j^2 ≤ 8*a*k i := by
    calc
      _ ≤ 4*T*E z D := by
        rw [E,mul_sum]
        exact sum_le_sum fun j _ => by
          linarith only [mul_le_mul_of_nonneg_left (edge j).2 (mul_nonneg (q j) (sq_nonneg (D j)))]
      _ ≤ 4*T*(2*(a*(k i/T))) := mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left fk (by norm_num))) (by positivity)
      _ = _ := by field_simp;ring
  obtain ⟨p,dp',hv⟩ := rows V
  have s1 := rep (p i.castSucc) (dp' _)
  have q0 : (p i.castSucc).eval 0 = 1 := by rw [←u.x0,hv,V.dc]
  simp only [hv,q0] at s1
  have s2 := Fdot V i i.castSucc
  rw [if_pos le_rfl] at s2
  have s3 := zero_poly V i.succ P (by simpa using (Nat.lt_succ_of_le dp))
  have s4 := Fdot V i i.succ
  rw [if_neg Fin.castSucc_lt_succ.not_ge] at s4
  have eq : K i/c-k i + k i * (∑ j, (z j-V.p j)*F V i j*(V.v i.castSucc j+V.v i.succ j)) =
      (∑ j, z j*x j*D j^2) + 2*k i * (∑ j, (V.p j-z j)*V.v i.succ j*D j) := by
    let r := (∑ j, z j*V.v i.castSucc j*P.eval (x j)) -
      (∑ j, V.p j*V.v i.castSucc j*F V i j) -
      (∑ j, V.p j*V.v i.succ j*P.eval (x j)) +
      (∑ j, V.p j*V.v i.succ j*F V i j)
    have zero : r=0 := by unfold r; rw [s1,s2,s3,s4];ring
    have add : ∀ b : ℝ, b=b+2*k i*r := by intro b;rw [zero];ring
    refine Eq.trans ?_ (add _).symm
    rw [←en half]
    conv_lhs => lhs;rhs;rw [←flux_sq V i]
    unfold r
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold D
    linear_combination z j * (2*P.eval (x j)-F V i j)*flux V i j -
      V.p j * F V i j * flux V i j
  rw [eq,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp mx).1 pk.le,
    mul_le_mul_of_nonneg_left (abs_le.mp mx).2 pk.le,high,pos,mul_nonneg pe pk.le]

theorem mass_error (i : Fin n) (half : 2*i.val ≤ n) (pe : 0 ≤ a)
    (fk : ∀ l : Fin n, E h (F V l) ≤ a*m i.castSucc) :
    |M i.castSucc/c-m i.castSucc + m i.castSucc *
        (∑ j, (z j-V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j))|
      ≤ 2*a*m i.castSucc := by
  have est (l : Fin n) (t : 2*l.val ≤ n) :
      let r := mass M l/c - mass m l - ∑ j, (V.p j-z j)*(F V l j)^2
      0 ≤ r ∧ r ≤ 2*a*m i.castSucc := by
    intro r
    obtain ⟨P,dp,q0,rep,_⟩ := target u l t
    obtain ⟨p,q,_,eq⟩ := error u l P dp rep
    unfold r
    rw [q0] at eq
    constructor <;> linarith only [p,q,eq,fk l]
  have cut (d : Vec n) :
      ∑ l ∈ pre i.castSucc, d l = d i.castSucc + ∑ l ∈ (pre i.castSucc).erase i.castSucc, d l :=
    (add_sum_erase _ _ ((CradleScale.mem _ _).mpr le_rfl)).symm
  let A := (pre i.castSucc).erase i.castSucc
  let r := (∑ l ∈ A, M l)/c - (∑ l ∈ A, m l) -
      ∑ j, (V.p j-z j)*(∑ l ∈ A, m l*V.v l j)^2
  have prev : 0 ≤ r ∧ r ≤ 2*a*m i.castSucc := by
    by_cases hi : i.val=0
    · have em : A=∅ := by
        ext l
        simp only [A,mem_erase,CradleScale.mem,notMem_empty,iff_false]
        intro h
        exact h.1 (Fin.ext (by have := h.2; simp only [Fin.le_def,Fin.val_castSucc] at *; omega))
      simpa [r,em] using (show 0 ≤ 2*a*m i.castSucc by have := V.hm i.castSucc; positivity)
    let l : Fin n := ⟨i.val-1,by omega⟩
    have prev : A=pre l.castSucc := by
      ext j
      simp only [A,mem_erase,CradleScale.mem,Fin.le_def,Fin.val_castSucc,Ne,Fin.ext_iff,l]
      omega
    unfold r
    rw [prev]
    exact est l (by unfold l;dsimp;omega)
  let r' := mass M i/c - mass m i - ∑ j, (V.p j-z j)*(F V i j)^2
  have ei : 0 ≤ r' ∧ r' ≤ 2*a*m i.castSucc := est i half
  have sub (j) : F V i j = m i.castSucc*V.v i.castSucc j + ∑ l ∈ A, m l*V.v l j :=
    cut (fun l => m l*V.v l j)
  have diff : r'-r = M i.castSucc/c-m i.castSucc + m i.castSucc *
        (∑ j, (z j-V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j)) := by
    have diff' : (∑ j, (V.p j-z j)*(∑ l ∈ A, m l*V.v l j)^2) -
        (∑ j, (V.p j-z j)*(F V i j)^2) = m i.castSucc *
          (∑ j, (z j-V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j)) := by
      rw [←sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun j _ => by rw [sub];ring
    unfold r' r mass
    rw [cut M,cut m,←diff']
    unfold A
    ring
  rw [←diff,abs_le]
  constructor <;> linarith only [prev.1,prev.2,ei.1,ei.2]
end
end CradleCompare
namespace CradleCompare
open Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x y w z h m M : Vec n} {k K : Fin n → ℝ}
  {c T a b : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem test (V : Spectral x m k) {e : ℝ} (pe : 0 ≤ e)
    (edge : ∀ j, 0 ≤ x j ∧ x j < 4*T) (cross : ∀ i j, k i ≤ T*m j)
    (small : ∀ j, (z j - V.p j)^2*(4*T-x j) ≤ e^2*(V.p j)^2*x j) (i : Fin n) :
    |∑ j, (z j - V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j)| ≤ e ∧
    |∑ j, (z j - V.p j)*F V i j*(V.v i.castSucc j+V.v i.succ j)| ≤ e := by
  obtain ⟨left,right⟩ := spring_chain_upper_edge_dual_estimates V edge cross i
  have neg (j) : 0 < 4*T-x j := sub_pos.mpr (edge j).2
  have pp (j) := V.pp j
  have pos (j) := (edge j).1
  have pm := V.hm i.castSucc
  have pk := V.hk i
  constructor
  · let g := fun j => e^2*V.p j*x j/(4*T-x j)
    let A := fun j => 2*F V i j-m i.castSucc*V.v i.castSucc j
    have hg (j) : 0 ≤ g j := div_nonneg (by have := pos j;have := pp j;positivity) (neg j).le
    have sq (j) : (V.p j-z j)^2 ≤ V.p j*g j := by
      unfold g;rw [sub_sq_comm,←mul_div_assoc,le_div_iff₀ (neg j)]
      linarith only [small j]
    have aa : E g A ≤ e^2 * m i.castSucc := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left left (sq_nonneg e))
      rw [E,mul_sum]
      exact sum_congr rfl fun j _ => by unfold g A; ring
    have bb : E V.p (V.v i.castSucc) = 1/m i.castSucc := by
      simpa [E,pow_two,mul_assoc] using V.orth i.castSucc i.castSucc
    have hh := CradleEdge.mixed (fun j => (V.pp j).le) hg sq A (V.v i.castSucc)
    rw [bb] at hh
    have h := hh.trans (mul_le_mul_of_nonneg_right aa (by positivity))
    rw [show e^2*m i.castSucc*(1/m i.castSucc)=e^2 by field_simp] at h
    have equ : (∑ j, (z j - V.p j)*V.v i.castSucc j*A j) =
        -∑ j, (V.p j-z j)*A j*V.v i.castSucc j := by
      rw [←sum_neg_distrib];exact sum_congr rfl fun j _ => by ring
    change |∑ j, (z j - V.p j)*V.v i.castSucc j*A j| ≤ e
    rw [equ,abs_neg]
    nlinarith only [h,pe]
  · let g := fun j => e^2*V.p j/(4*T-x j)
    let A := fun j => V.v i.castSucc j + V.v i.succ j
    let r := fun j => V.p j*x j
    let v := fun j => r j-(z j-V.p j)
    have hg (j) : 0 ≤ g j := div_nonneg (by have := pp j;positivity) (neg j).le
    have pr (j) : 0 ≤ r j := mul_nonneg (pp j).le (pos j)
    have sq (j) : (r j-v j)^2 ≤ r j*g j := by
      unfold g v;rw [sub_sub_cancel,←mul_div_assoc,le_div_iff₀ (neg j)]
      unfold r;linarith only [small j]
    have aa : E g A * k i ≤ e^2 := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left right (sq_nonneg e)).trans_eq (mul_one _))
      rw [E,sum_mul,mul_sum]
      exact sum_congr rfl fun j _ => by unfold g A;ring
    have bb : E r (F V i) = k i := flux_sq V i
    have hh := CradleEdge.mixed pr hg sq A (F V i)
    rw [bb] at hh
    have h := hh.trans aa
    have equ : (∑ j, (z j - V.p j)*F V i j*A j) = ∑ j, (r j-v j)*A j*F V i j := by
      exact sum_congr rfl fun j _ => by unfold v;ring
    change |∑ j, (z j - V.p j)*F V i j*A j| ≤ e
    rw [equ]
    nlinarith only [h,pe]
end
end CradleCompare

open CradleCompare CradleScale Finset
set_option maxHeartbeats 2000000

theorem spring_chain_component_first_variations {n : ℕ}
    {x y m M z : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {c T a e : ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0 = 0) (y0 : y 0 = 0) (pc : 0 < c)
    (mom : CradleScale.moments n x z y (CradleScale.wf W c))
    (pt : 0 < T) (edge : ∀ j, 0 ≤ x j ∧ x j < 4*T)
    (cross : ∀ i j, k i ≤ T*m j)
    (pa : 0 ≤ a) (pe : 0 ≤ e)
    (lo : ∀ j, V.p j ≤ 2*z j)
    (rel : ∀ j, (z j-V.p j)^2*T ≤ a*V.p j^2*x j)
    (near : ∀ j, (z j-V.p j)^2*(4*T-x j) ≤ e^2*V.p j^2*x j)
    (i : Fin n) :
    (2*i.val ≤ n → |M i.castSucc/c - m i.castSucc| ≤ (e+2*a)*m i.castSucc) ∧
    (2*i.val+1 ≤ n → |K i/c - k i| ≤ (e+48*a)*k i) := by
  let h := fun j => a*V.p j*x j/T
  have ph (j) : 0 ≤ h j := by
    have pw := V.pp j
    have px := (edge j).1
    unfold h;positivity
  have sq (j) : (V.p j-z j)^2 ≤ V.p j*h j := by
    unfold h
    rw [sub_sq_comm,←mul_div_assoc,le_div_iff₀ pt]
    linarith only [rel j]
  have u : Couple V W z h c := ⟨x0,y0,pc,mom,ph,lo,sq⟩
  have fk (l : Fin n) : E h (F V l) = a*(k l/T) := by
    rw [←flux_sq V l,E,sum_div,mul_sum]
    exact sum_congr rfl fun j _ => by unfold h;ring
  have pm := V.hm i.castSucc
  have pk := V.hk i
  obtain ⟨ma,sp⟩ := CradleCompare.test V pe edge cross near i
  constructor
  · intro hi
    have f (l : Fin n) : E h (F V l) ≤ a*m i.castSucc := by
      rw [fk]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ pt).mpr (by linarith only [cross l i.castSucc])) pa
    have t := mass_error u i hi pa f
    rw [abs_le] at t ma ⊢
    constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_left ma.1 pm.le,
      mul_le_mul_of_nonneg_left ma.2 pm.le]
  intro hi
  have fk' : E h (F V i) ≤ 4*a*(k i/T) := by
    rw [fk]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have nv : E h (V.v i.succ) ≤ 4*a*(T/k i) := by
    have sm : E V.p (V.v i.succ) = 1/m i.succ := by
      simpa [E,pow_two,mul_assoc] using V.orth i.succ i.succ
    calc
      _ ≤ 4*a*E V.p (V.v i.succ) := by
        rw [E,E,mul_sum]
        apply sum_le_sum
        intro j _
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold h
        rw [div_le_iff₀ pt]
        linarith only [mul_le_mul_of_nonneg_left (edge j).2.le (mul_nonneg pa (V.pp j).le)]
      _ ≤ _ := by
        rw [sm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (V.hm _) pk]
        linarith only [cross i i.succ]
  have t := spring u i hi pt (fun j => ⟨(edge j).1,(edge j).2.le⟩)
    (by positivity : 0 ≤ 4*a) fk' nv
  rw [abs_le] at t sp ⊢
  constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_left sp.1 pk.le,
    mul_le_mul_of_nonneg_left sp.2 pk.le]
