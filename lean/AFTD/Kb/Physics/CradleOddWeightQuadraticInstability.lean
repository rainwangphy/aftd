import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormQuadraticDrift
import AFTD.Kb.Physics.CradleQuarterKernelIdentity
import AFTD.Kb.Physics.CradleResonantBalancedWeights
import AFTD.Kb.Physics.CradleOddWeightLogarithmicInstability
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.CradleGridProjection
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_odd_weight_quadratic_instability

Topic: classical_mechanics   Node: 843acc2b47cf

Provenance: original. Related work: OP-3551. AFTD analysis of the stability problem underlying the inverse design in arXiv:2008.01685, Sections III–V. Fixed-grid perturbations only, without assuming a second physical chain. Extends cradle_odd_weight_logarithmic_instability by imposing simultaneous signed response estimates.

For natural numbers m≥10⁶ and n with N=n+1=8·2^m+2 and real 0<e≤10^(-8), there are uniform chain spectral data V of type CradleResonance.Uni n, a real list z, a spring index i=2·2^m and polynomials p,q over the reals with the following properties. On the fixed grid xⱼ=(2N sin(jπ/(2N)))² write w=V.p, v=V.v, Fₗⱼ=∑_{a≤l}vₐⱼ. Then |wⱼ−zⱼ|≤e wⱼ, with changes only at indices of form 4r+1 satisfying 2j≤N. For every l=0,…,n−1 one has |∑ⱼ(zⱼ−wⱼ)vₗⱼFₗⱼ|≤5400e. The polynomials p,q have value one at zero, degree at most i, and are orthogonal on x to all polynomials of degree below i for weights w,z respectively. The values of p on x equal vᵢ, its w squared norm is one and the z squared norm M of q is positive. Write S=∑ⱼ(zⱼ−wⱼ)vᵢⱼ(2Fᵢⱼ−vᵢⱼ). Then |S|≤11000e and S−log M≥e²m/512.
-/

namespace CradleTone
open Finset CradleScale CradleResonance Polynomial
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 3000000
variable {n : ℕ} (V : Uni n) {i : Fin n} {z : Vec n} {p q l k : ℝ[X]} {e : ℝ}

theorem projection {d : ℕ} (z : Vec n) (p : ℝ[X]) :
    ∃ l : ℝ[X], (l=0 ∨ l.natDegree < d) ∧
      ∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) → proj grid V.p l f =
        ∑ j, (z j-V.p j)*p.eval (grid j)*f.eval (grid j) := by
  let v := fun j => (z j-V.p j)*p.eval (grid j)/V.p j
  let g := Lagrange.interpolate univ grid v
  have eq (j) : V.p j*g.eval (grid j)=(z j-V.p j)*p.eval (grid j) := by
    have y : g.eval (grid j) = v j :=
      Lagrange.eval_interpolate_at_node _ (mb n).1.injective.injOn (mem_univ j)
    rw [y]
    exact mul_div_cancel₀ _ (V.pp _).ne'
  obtain ⟨l,dl,ol⟩ := cradle_grid_projection (d:=d) grid V.p (fun j => (V.pp j).le) g
  refine ⟨l,dl,fun f df => ?_⟩
  have t := ort_zero ol f df
  rw [show proj grid V.p l f = proj grid V.p g f - proj grid V.p (g-l) f by
    rw [proj,proj,proj,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [eval_sub];ring,t,sub_zero]
  exact sum_congr rfl fun i _ => by rw [eq]

def gram (V : Uni n) (i j k : Fin (n+1)) :=
  localSum V i j k - V.v i j*V.v i k

theorem rep (i : Fin n) (f : ℝ[X]) (df : f=0 ∨ f.natDegree < i.val) (j) :
    ∑ k, V.p k*f.eval (grid k)*gram V i.castSucc j k = f.eval (grid j) := by
  let u := fun r k => V.p k*V.v r k*f.eval (grid k)*V.v r j
  have zero (r : Fin (n+1)) (s : i.castSucc ≤ r) : ∑ k, u r k=0 := by
    have q : ∑ k, V.p k*V.v r k*f.eval (grid k)=0 := by
      rcases df with t|t
      · simp [t]
      exact zero_poly V r f (t.trans_le s)
    unfold u;rw [←sum_mul,q,zero_mul]
  have c (k) : (∑ r, V.v r j*V.v r k)*V.p k=if j=k then 1 else 0 := by
    simpa only [mul_one] using V.complete j k
  calc
    _ = (∑ r ∈ pre i.castSucc, ∑ k, u r k) - ∑ k, u i.castSucc k := by
      rw [sum_comm,←sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [gram,localSum,mul_sub,mul_sum]
      congr 1
      · exact sum_congr rfl fun r _ => by unfold u;ring
      unfold u;ring
    _ = ∑ r, ∑ k, u r k := by
      rw [zero _ le_rfl,sub_zero]
      exact sum_subset (subset_univ _) fun r _ nr => zero r (le_of_not_ge (by rwa [←CradleScale.mem]))
    _ = ∑ k, (if j=k then (1:ℝ) else 0)*f.eval (grid k) := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [←c k,sum_mul,sum_mul]
      exact sum_congr rfl fun r _ => by unfold u;ring
    _ = _ := by simp

theorem gramPoly (i : Fin n) (j) :
    ∃ f : ℝ[X], (f=0 ∨ f.natDegree < i.val) ∧
      ∀ k, f.eval (grid k)=gram V i.castSucc j k := by
  obtain ⟨u,d,r⟩ := CradleScale.rows V
  let S := (pre i.castSucc).erase i.castSucc
  let f := ∑ l ∈ S, C (V.v l j)*u l
  refine ⟨f,?_,?_⟩
  · by_cases hi : i.val=0
    · left
      have a : S=∅ := by
        ext l
        simp only [S,mem_erase,CradleScale.mem,notMem_empty,iff_false,ne_eq,Fin.ext_iff,
          Fin.le_def,Fin.val_castSucc];omega
      simp [f,a]
    right
    have sm : f.natDegree ≤ i.val-1 := by
      apply natDegree_sum_le_of_forall_le
      intro l h
      refine (natDegree_C_mul_le _ _).trans ((d _).trans ?_)
      simp only [S,mem_erase,CradleScale.mem,ne_eq,Fin.ext_iff,Fin.le_def,Fin.val_castSucc] at h
      omega
    omega
  intro k
  have h : i.castSucc ∈ pre i.castSucc := (CradleScale.mem _ _).mpr le_rfl
  simp only [gram,localSum,f,eval_finsetSum,eval_mul,eval_C,r,S]
  rw [←sum_erase_add _ _ h,add_sub_cancel_right]

variable {V}
variable (h : CradleDrift.Data grid V.p z p q l i.val e)
variable (hp : ∀ j, p.eval (grid j)=V.v i.castSucc j)
include h hp

theorem projected (j) :
    l.eval (grid j) = ∑ k, (z k-V.p k)*V.v i.castSucc k*gram V i.castSucc j k := by
  obtain ⟨f,d,r⟩ := gramPoly V i j
  have a := h.projL f d
  simp only [proj,r,hp] at a
  exact (rep V i l h.dl j).symm.trans a

omit h hp in
theorem contraction (a b f w : Vec n) (M : Fin (n+1) → Vec n)
    (u : ∀ j k, M j k=M k j)
    (r : ∀ j k, f j≠0 → f k≠0 →
      2*M j k*(a j*b k+b j*a k) = (b j*b k-a j*a k)*a j*a k +
        (if j=k then a j*b j/w j else 0)) :
    4*(∑ j, f j*b j*(∑ k, f k*a k*M j k)) =
      (∑ j, f j*a j*b j)^2-(∑ j, f j*a j*a j)^2 +
        ∑ j, (f j)^2*(a j*b j/w j) := by
  let A := fun j k => f j*b j*(f k*a k*M j k)
  let D := fun j => f j^2*(a j*b j/w j)
  have id (j k) :
      2*(A j k + A k j) =
        f j*a j*b j*(f k*a k*b k)- f j*a j*a j*(f k*a k*a k) +
          if j=k then D j else 0 := by
    unfold A D
    by_cases p : f j=0
    · simp [p]
    by_cases q : f k=0
    · by_cases y : j=k
      · subst k;contradiction
      simp [q,y]
    rw [u k j]
    have e := r j k p q
    by_cases ne : j=k
    · subst k
      rw [if_pos rfl] at e ⊢
      linear_combination f j^2*e
    rw [if_neg ne] at e ⊢
    linear_combination f j*f k*e
  have y := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ =>
    sum_congr (s₁:=univ) (s₂:=univ) rfl (fun k _ => id j k))
  have eq : (∑ j, ∑ k, A k j) = ∑ j, ∑ k, A j k := sum_comm
  simp only [←mul_sum,sum_add_distrib,sum_sub_distrib,←sum_mul,sum_ite_eq,
    mem_univ,if_true,eq] at y
  have xy : (∑ j, f j*b j*(∑ k, f k*a k*M j k))=∑ j, ∑ k, A j k := by
    unfold A;simp only [mul_sum]
  rw [xy]
  unfold D at y
  linarith only [y]

omit hp in
theorem energy (one : E V.p (ev grid p) = 1) : E V.p (ev grid l) ≤ e^2 := by
  have eq : E V.p (ev grid l)=∑ j, (z j-V.p j)*p.eval (grid j)*l.eval (grid j) := by
    rw [←h.projL l h.dl]
    exact sum_congr rfl fun j _ => by unfold ev;ring
  have ineq : 2*E V.p (ev grid l) ≤ e^2*E V.p (ev grid p)+E V.p (ev grid l) := by
    conv_lhs => rw [eq]
    rw [E,E,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    let P := p.eval (grid j)
    let T := l.eval (grid j)
    have b : (z j-V.p j)*P*T ≤ e*V.p j*|P| *|T| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.ne j) (abs_nonneg _)) (abs_nonneg _)
    have g := mul_nonneg (h.pw j) (sq_nonneg (e*|P|-|T|))
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at g
    change 2*((z j-V.p j)*P*T) ≤ e^2*(V.p j*P^2)+V.p j*T^2
    linarith only [g,b]
  linarith only [ineq,one,congrArg (fun a => e^2*a) one]

theorem gain (k : ℝ[X]) (hk : CradleSecond.Second grid V.p z l k i.val)
    (size : n+1=2*(2*i.val+1)) (support : ∀ j, z j≠V.p j → active j)
    (one : E V.p (ev grid p) = 1) :
    let a := V.v i.castSucc
    let b := partialRow V i.castSucc
    let D := ∑ j, (z j-V.p j)^2*(a j*b j/V.p j)
    let S := ∑ j, (z j-V.p j)*a j*b j
    E z (ev grid p)-1 + 2*l.eval 0 = S ∧
      D/4-2*e^2 ≤ 2*k.eval 0-(l.eval 0)^2 := by
  let a := V.v i.castSucc
  let b := partialRow V i.castSucc
  let f := fun j => z j-V.p j
  let U := ∑ j, f j*a j*a j
  let S := ∑ j, f j*a j*b j
  let M := half V i.castSucc
  let D := ∑ j, f j^2*(a j*b j/V.p j)
  let L := E V.p (ev grid l)
  have jx : grid (n:=n) 0=0 := by simp [grid,theta]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨K,dk,ek⟩,_⟩ := CradleEdge.polydata V i jx
  have ker (g : ℝ[X]) (dg : g=0 ∨ g.natDegree < i.val) : proj grid V.p g K=g.eval 0 := by
    rcases dg with t|t
    · simp [t,proj]
    calc
      _ = (∑ j, V.p j*g.eval (grid j)*CradleScale.F V i j) -
          ∑ j, V.p j*V.v i.castSucc j*g.eval (grid j) := by
        rw [proj,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [ek];ring
      _ = _ := by rw [CradleEdge.represents V i g t.le,zero_poly V i.castSucc g t,sub_zero]
  have row (j) : b j=2*K.eval (grid j)+a j := by
    rw [ek]
    simp only [a,b,partialRow,CradleScale.F,one_mul]
    ring
  have su : S=2*l.eval 0 + U := by
    rw [←ker l h.dl,h.projL K dk]
    unfold S U
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hp,row];unfold f a;ring
  have eu : E z (ev grid p)-1 = U := by
    rw [←one,E,E,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold ev;rw [hp];unfold f a;ring
  refine ⟨by change _ = S;linarith only [su,eu],?_⟩
  have sb : (∑ j, f j*b j*l.eval (grid j))=2*k.eval 0+L := by
    have l2 : L=∑ j, f j*a j*l.eval (grid j) := by
      have y := h.projL l h.dl
      simp only [hp] at y
      exact (show L = proj grid V.p l l by
        exact sum_congr rfl fun j _ => by unfold ev;ring).trans y
    rw [←ker k hk.dk,hk.projK K dk,l2,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [row];unfold f;ring
  have sym (j k) : M j k=M k j := by
    simp only [M,half,localSum,mul_comm]
  have c : 4*(∑ j, f j*b j*(∑ l, f l*a l*M j l))=S^2-U^2+D :=
    contraction a b f V.p M sym (fun j k p q =>
      cradle_quarter_kernel_identity V i size j k
        (support j (sub_ne_zero.mp p)) (support k (sub_ne_zero.mp q)))
  have r (j) : (∑ r, f r*a r*M j r) = l.eval (grid j)+U*a j/2 := by
    rw [projected h hp]
    unfold U
    rw [sum_mul,sum_div,←sum_add_distrib]
    exact sum_congr rfl fun r _ => by unfold f M a half gram;ring
  have u : (∑ j, f j*b j*(∑ l, f l*a l*M j l)) =
      (∑ j, f j*b j*l.eval (grid j))+U*S/2 := by
    unfold S
    rw [mul_sum,sum_div,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [r];ring
  have bound : U^2 ≤ e^2 := by
    have ss := CradleDrift.Sbound h
    rw [one,eu,mul_one] at ss
    simpa using pow_le_pow_left₀ (abs_nonneg _) ss 2
  rw [u,sb,su] at c
  change D/4-2*e^2 ≤ _
  linarith only [c,bound,show L≤e^2 from energy h one,sq_nonneg e]


end
end CradleTone

open CradleTone CradleResonance Finset CradleScale Polynomial
set_option maxHeartbeats 2000000

theorem cradle_odd_weight_quadratic_instability {m n : ℕ} (hm : 10^6 ≤ m)
    (hn : n+1=8*2^m+2) {e : ℝ} (pe : 0 < e) (se : e ≤ 1/10^8) :
    ∃ (V : CradleResonance.Uni n) (z : Fin (n+1) → ℝ)
      (i : Fin n) (p q : Polynomial ℝ),
      i.val=2*2^m ∧ CradleScale.near e V.p z ∧
      (∀ j, z j ≠ V.p j → (∃ r, j.val=4*r+1) ∧ 2*j.val ≤ n+1) ∧
      (∀ l : Fin n, |∑ j, (z j-V.p j)*V.v l.castSucc j*CradleScale.F V l j| ≤ 5400*e) ∧
      p.eval 0=1 ∧ p.natDegree ≤ i.val ∧ CradleScale.ort CradleResonance.grid V.p p i.val ∧
      CradleScale.E V.p (CradleScale.ev CradleResonance.grid p)=1 ∧
      CradleScale.ev CradleResonance.grid p=V.v i.castSucc ∧
      q.eval 0=1 ∧ q.natDegree ≤ i.val ∧ CradleScale.ort CradleResonance.grid z q i.val ∧
      0 < CradleScale.E z (CradleScale.ev CradleResonance.grid q) ∧
      let S := ∑ j, (z j-V.p j)*V.v i.castSucc j*CradleResonance.partialRow V i.castSucc j
      |S| ≤ 11000*e ∧ e^2*m/512 ≤ S - Real.log (CradleScale.E z (CradleScale.ev CradleResonance.grid q)) := by
  obtain ⟨sm,⟨V⟩⟩ := CradleResonance.mb n
  let i : Fin n := ⟨2*2^m,by omega⟩
  have x0 : grid (n:=n) 0=0 := by simp [CradleResonance.grid,CradleResonance.theta]
  have pw0 : V.p 0=1/((n:ℝ)+1) := by
    rw [eq_div_iff (by positivity),mul_comm]
    simpa [V.dc,nsmul_eq_mul] using V.complete 0 0
  obtain ⟨z,ne,even,est,rise⟩ := cradle_resonant_balanced_weights hn V i rfl pe.le
  obtain ⟨p,_,p0,dp,op,ep0,eq,_⟩ := CradleEdge.polydata V i x0
  have ep : E V.p (ev grid p) = 1 := by simpa using ep0
  have px (j : Fin (n+1)) : 0 ≤ grid j := x0 ▸ sm.monotone (Fin.zero_le j)
  obtain ⟨q,q0,dq,oq,pq⟩ := CradleResonance.normalize V.pp px ne (by linarith) dp op ep
  refine ⟨V,z,i,p,q,rfl,ne,even,est,p0,dp,op,ep,eq,q0,dq,oq,pq,?_⟩
  obtain ⟨l,dl,pl⟩ := CradleTone.projection (d:=i.val) V z p
  obtain ⟨k,dk,pk⟩ := CradleTone.projection (d:=i.val) V z l
  have h : CradleDrift.Data grid V.p z p q l i.val e :=
    ⟨px,fun j => (V.pp j).le,pe.le,by linarith,ne,dp,dq,dl,p0,q0,op,oq,
      by rw [ep];norm_num,pq,pl⟩
  have a := cradle_log_norm_quadratic_drift h dk pk x0 CradleResonance.floor (by positivity)
    (by rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]) (CradleResonance.radius hn)
    (fun _ => by rw [ep,pw0,mul_one])
  have u := CradleTone.gain h (fun j => congrFun eq j) k ⟨dk,pk⟩
    (by change n+1=2*(2*(2*2^m)+1);omega) even ep
  dsimp only at u a ⊢
  rw [ep,div_one,div_one] at a
  have he : |E z (ev grid p)-1| ≤ e := by simpa only [ep,mul_one] using CradleDrift.Sbound h
  constructor
  · have t : (∑ j, (z j-V.p j)*V.v i.castSucc j*CradleResonance.partialRow V i.castSucc j) =
        2*(∑ j, (z j-V.p j)*V.v i.castSucc j*CradleScale.F V i j) - (E z (ev grid p)-1) := by
      rw [show E z (ev grid p)-1=E z (ev grid p)-E V.p (ev grid p) from by rw [ep],
        E,E,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [eq]
      simp only [partialRow,CradleScale.F,one_mul]
      ring
    rw [t,abs_le]
    constructor <;> linarith only [(abs_le.mp (est i)).1,(abs_le.mp (est i)).2,
      (abs_le.mp he).1,(abs_le.mp he).2,pe]
  push_cast at a
  have ma : (10:ℝ)^6 ≤ m := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_left se (sq_nonneg e)
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [(abs_le.mp a).2,u.1,u.2,rise,mul_le_mul_of_nonneg_left ma (sq_nonneg e),
    h1,h2,sq_nonneg e]
