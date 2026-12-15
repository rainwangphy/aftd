import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.CradleGridProjection
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_odd_weight_logarithmic_instability

Topic: classical_mechanics   Node: 5dedcc5c28e8

Provenance: original. Related work: AFTD analysis of OP-3551, inspired by arXiv:2008.01685, Sections III–V. Tests the logarithmic loss in cradle_dyadic_polynomial_stability on the uniform free chain by perturbing the weights of odd modes. The perturbed weights need not be the spectral data of an odd-gap chain.

Let m,n be natural numbers with m≥1 and N=n+1=8·2^m+2. For any real 0<e≤1/1000000 there exist x,z indexed by Fin(n+1), spectral data V for unit masses with constant stiffness N², explicitly of type `CradleCuts.Spectral x (fun _ => 1) (fun _ : Fin n => ((n:ℝ)+1)^2)`, and real polynomials p,q. The list x is strictly increasing with x₀=0, xⱼ≥1 for j≠0 and xⱼ≤2^(3m+14)/N for all j. Write w=V.p. Then w₀=1/N, `CradleScale.near e V.p z` (that is, |wⱼ−zⱼ|≤ewⱼ for all j) and zⱼ=wⱼ whenever j.val is even. Put d=2·2^m. Both p and q have natural degree at most d, value one at zero and are orthogonal on x to every polynomial of degree below d for weights w and z respectively (CradleScale.ort x V.p p d and CradleScale.ort x z q d). The w squared norm CradleScale.E V.p (CradleScale.ev x p) equals one. The z squared norm CradleScale.E z (CradleScale.ev x q) is positive with logarithm at least e·m/128.
-/

namespace CradleResonance
open CradleCuts hiding P
open CradleScale Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x : Vec n} {e : ℝ}

def theta (j : Fin (n+1)) := j.val*Real.pi/(2*((n:ℝ)+1))
def grid (j : Fin (n+1)) := ((n:ℝ)+1)^2*(2-2*Real.cos (2*theta j))
def springs (_ : Fin n) := ((n:ℝ)+1)^2
abbrev Uni (n : ℕ) := Spectral (grid (n:=n)) (fun _ => 1) springs

theorem mb (n : ℕ) : StrictMono (grid (n:=n)) ∧ Nonempty (Uni n) := by
  obtain ⟨sm,_,modes⟩ := CradleModes.freeModes n
  have e (j : Fin (n+1)) : 2*theta j = j.val*Real.pi/((n:ℝ)+1) := by unfold theta;field_simp
  have mono : StrictMono (grid (n:=n)) := by
    intro i j ij
    rw [grid,grid,e,e]
    exact mul_lt_mul_of_pos_left (sm ij) (by positivity)
  refine ⟨mono,makeSpectral (by simp [grid,theta]) mono.injective
    (fun _ => by norm_num) (fun _ => by unfold springs;positivity)
    (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro j
  obtain ⟨v,ne,h⟩ := modes j
  have ev (y : Vec n) : CradleModes.E springs v y =
      grid j * CradleModes.M (fun _ => 1) v y := by
    rw [grid,e,mul_assoc,←h,CradleModes.E,CradleModes.E,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold springs;ring
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,ne,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero,Matrix.smul_mulVec]
  ext i
  have t := ev (fun l => if l=i then 1 else 0)
  rw [CradleMean.energy] at t
  simpa [dotProduct,CradleModes.M,Matrix.mulVec_diagonal] using t

theorem ang (j : Fin (n+1)) : 0 ≤ theta j ∧ theta j < Real.pi/2 := by
  unfold theta
  refine ⟨by positivity,?_⟩
  have g : (j.val:ℝ) < (n:ℝ)+1 := by exact_mod_cast j.isLt
  field_simp
  <;> linarith

theorem formula (j : Fin (n+1)) :
    grid j = (2*((n:ℝ)+1)*Real.sin (theta j))^2 := by
  rw [grid,Real.cos_two_mul_eq_one_sub]
  ring

theorem floor (j : Fin (n+1)) (h : j≠0) : 1 ≤ grid j := by
  have pp := Real.pi_pos
  have l := Real.mul_le_sin (ang j).1 (ang j).2.le
  have v : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val from Fin.pos_of_ne_zero h)
  have s : 1 ≤ 2*((n:ℝ)+1)*Real.sin (theta j) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity))
    unfold theta;field_simp;linarith
  rw [formula]
  exact one_le_pow₀ s

def partialRow (V : Uni n) (i j : Fin (n+1)) :=
    2*(∑ l ∈ pre i, V.v l j) - V.v i j

theorem initRow (V : Uni n) (j) : partialRow V 0 j = 1 := by
  have p : pre (0 : Fin (n+1)) = {0} := by
    ext i;rw [CradleScale.mem,mem_singleton];exact ⟨fun l => le_antisymm l (Fin.zero_le _),fun e => e.le⟩
  rw [partialRow,p,sum_singleton,V.init];norm_num

theorem nextRow (V : Uni n) (i : Fin n) (j) :
    partialRow V i.succ j = partialRow V i.castSucc j + V.v i.castSucc j + V.v i.succ j := by
  have eq : pre i.succ = insert i.succ (pre i.castSucc) := by
    ext l
    rw [CradleScale.mem,mem_insert,CradleScale.mem]
    change l.val ≤ i.val+1 ↔ l=i.succ ∨ l.val ≤ i.val
    constructor
    · intro a
      by_cases h : l.val=i.val+1
      · left;exact Fin.ext h
      right;omega
    rintro (rfl|h)
    · exact le_rfl
    omega
  unfold partialRow
  rw [eq,sum_insert (by rw [CradleScale.mem];exact Fin.castSucc_lt_succ.not_ge)]
  ring

theorem pair (V : Uni n) (i j : Fin (n+1)) :
    V.v i j * Real.cos (theta j) = Real.cos ((2*i.val+1:ℝ)*theta j) ∧
    partialRow V i j * Real.sin (theta j) = Real.sin ((2*i.val+1:ℝ)*theta j) := by
  let c := Real.cos (theta j)
  let s := Real.sin (theta j)
  have g : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  induction i using Fin.induction with
  | zero => simp [V.init,initRow]
  | succ i ih =>
    have b : 2*s^2*(partialRow V i.castSucc j + V.v i.castSucc j) =
        V.v i.castSucc j - V.v i.succ j := by
      have r := flux V i j
      rw [formula,springs] at r
      simp only [CradleScale.F,one_mul] at r
      apply mul_left_cancel₀ (show ((n:ℝ)+1)^2 ≠ 0 by positivity)
      unfold partialRow s
      linear_combination r
    let a := (2*(i.val:ℝ)+1)*theta j
    have a1 : Real.cos a = V.v i.castSucc j*c := ih.1.symm
    have a2 : Real.sin a = partialRow V i.castSucc j*s := ih.2.symm
    have t : (2*(i.succ.val:ℝ)+1)*theta j = a+2*theta j := by unfold a;rw [Fin.val_succ];push_cast;ring
    rw [nextRow,t,Real.cos_add,Real.sin_add,Real.cos_two_mul_eq_one_sub,Real.sin_two_mul,a1,a2]
    change V.v i.succ j*c = V.v i.castSucc j*c*(1-2*s^2)-partialRow V i.castSucc j*s*(2*s*c) ∧
      (partialRow V i.castSucc j + V.v i.castSucc j + V.v i.succ j)*s =
      partialRow V i.castSucc j*s*(1-2*s^2)+V.v i.castSucc j*c*(2*s*c)
    constructor
    · linear_combination c*b
    linear_combination s*b - 2*s*V.v i.castSucc j*g

theorem wp (V : Uni n) (j) :
    Real.cos (theta j)^2 ≤ ((n:ℝ)+1)*V.p j := by
  have t := V.complete j j
  simp only [if_true,eq_self,mul_one] at t
  have b (i) : Real.cos (theta j)^2*(V.v i j*V.v i j) ≤ 1 := by
    rw [←sq,←mul_pow,mul_comm, (pair V i j).1]
    exact Real.cos_sq_le_one _
  have h := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [←mul_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at h
  linarith only [mul_le_mul_of_nonneg_right h (V.pp j).le,
    congrArg (fun a : ℝ => Real.cos (theta j)^2*a) t]

end
end CradleResonance

namespace CradleResonance
open CradleCuts hiding P
open CradleScale Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x : Vec n} {e : ℝ}

theorem freq (V : Uni n) {i j : Fin (n+1)} {r : ℕ}
    (h : n+1=2*(2*i.val+1)) (j0 : j.val = 4*r+1) (hj : 2*j.val ≤ n+1) :
    1/(32*((r:ℝ)+1)) ≤ V.p j*V.v i j*partialRow V i j := by
  let N := (n:ℝ)+1
  let u := theta j
  let a := (2*(i.val:ℝ)+1)*u
  have p := Real.pi_pos
  have v : N = 2*(2*(i.val:ℝ)+1) := by unfold N;exact_mod_cast h
  have id : 2*a=Real.pi/2+(r:ℝ)*(2*Real.pi) := by
    unfold a u theta
    rw [j0,show (n:ℝ)+1=N from rfl,v]
    push_cast;field_simp;ring
  let s := Real.sin u
  let c := Real.cos u
  have low : Real.pi/(2*N) ≤ u := by
    unfold u theta N
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [j0];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have pos : 0 < N := by unfold N;positivity
  have pu := lt_of_lt_of_le (show 0 < Real.pi/(2*N) by positivity) low
  have mu : u ≤ Real.pi/4 := by
    have b : 2*(j.val:ℝ) ≤ n+1 := by exact_mod_cast hj
    unfold u theta
    field_simp;linarith
  have sp : 0<s := Real.sin_pos_of_pos_of_lt_pi pu (by linarith)
  have cp : 1/2 ≤ c := by
    rw [←Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi pu.le (by linarith) (by linarith)
  have cp' : 0<c := by linarith
  have b : N*s ≤ 8*((r:ℝ)+1) := by
    refine (mul_le_mul_of_nonneg_left (Real.sin_le pu.le) pos.le).trans ?_
    unfold u theta N
    rw [j0];push_cast;field_simp
    nlinarith [Real.pi_lt_four,Nat.cast_nonneg (α:=ℝ) r]
  have t : 2*(partialRow V i j*s)*(V.v i j*c) = 1 := by
    have v1 : V.v i j*c = Real.cos a := (pair V i j).1
    have v2 : partialRow V i j*s = Real.sin a := (pair V i j).2
    rw [v1,v2,←Real.sin_two_mul,id,Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]
  have q : c^2 ≤ N*V.p j := wp V j
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*N*s*c by positivity)
  have z := mul_le_mul_of_nonneg_left b cp'.le
  have y := mul_le_mul_of_nonneg_right cp (show 0 ≤ c*((r:ℝ)+1) by positivity)
  linarith only [z,y,mul_le_mul_of_nonneg_right q (show 0 ≤ (r:ℝ)+1 by positivity),
    congrArg (fun a : ℝ => N*V.p j*((r:ℝ)+1)*a) t]

theorem harm (m : ℕ) :
    (m:ℝ)/64 ≤ ∑ r ∈ range (2^m), 1/(32*((r:ℝ)+1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let f := fun r : ℕ => 1/(32*((r:ℝ)+1))
    have b : 1/64 ≤ ∑ j ∈ range (2^m), f (2^m+j) := by
      calc
        1/64 = ∑ _j ∈ range (2^m), 1/(64*(2:ℝ)^m) := by
          rw [sum_const,card_range,nsmul_eq_mul];push_cast;field_simp
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          have g : (j:ℝ)+1 ≤ 2^m := by exact_mod_cast (show j+1 ≤ 2^m from mem_range.mp hj)
          apply one_div_le_one_div_of_le (by positivity)
          push_cast;linarith
    rw [pow_succ,mul_two,sum_range_add]
    unfold f at b
    push_cast at b ⊢;linarith

theorem variation (V : Uni n) (i : Fin n) (m : ℕ)
    (hn : n+1=8*2^m+2) (hi : i.val=2*2^m) (pe : 0 ≤ e) :
    ∃ z : Vec n, near e V.p z ∧ (∀ j : Fin (n+1), Even j.val → z j=V.p j) ∧
      e*m/64 ≤ ∑ j, (z j-V.p j)*V.v i.castSucc j*
        (2*CradleScale.F V i j - V.v i.castSucc j) := by
  let J : Fin (2^m) → Fin (n+1) := fun r => ⟨4*r.val+1,by omega⟩
  let S := univ.image J
  let z := fun j => if j∈S then V.p j + e*V.p j else V.p j
  have ij : Function.Injective J := by
    intro r s h
    have t := congrArg Fin.val h
    simp only [J] at t
    exact Fin.ext (by omega)
  refine ⟨z,?_,?_,?_⟩
  · intro j
    have u := mul_nonneg pe (V.pp j).le
    unfold z;split_ifs
    · rw [abs_le];constructor <;> linarith
    simpa using u
  · intro j hj
    apply if_neg
    intro a
    obtain ⟨r,_,rfl⟩ := mem_image.mp a
    obtain ⟨l,t⟩ := hj
    change 4*r.val+1=l+l at t
    omega
  let g := fun j => (z j - V.p j)*V.v i.castSucc j*
    (2*CradleScale.F V i j - V.v i.castSucc j)
  have a : ∑ j, g j = ∑ r, g (J r) := by
    rw [←sum_image ij.injOn]
    apply (sum_subset (subset_univ S) ?_).symm
    intro j _ hj
    simp [g,z,show j ∉ S from hj]
  change _ ≤ ∑ j, g j
  rw [a]
  have b := mul_le_mul_of_nonneg_left (harm m) pe
  rw [←Fin.sum_univ_eq_sum_range,mul_sum] at b
  refine le_trans (by linarith only [b] : e*m/64 ≤ ∑ r : Fin (2^m), e*(1/(32*((r.val:ℝ)+1)))) ?_
  refine sum_le_sum fun r _ => ?_
  have t := freq V (i:=i.castSucc) (j:=J r) (r:=r.val)
    (by rw [Fin.val_castSucc];omega) rfl (by simp only [J];omega)
  have k : J r ∈ S := mem_image_of_mem _ (mem_univ r)
  have eq : 2*CradleScale.F V i (J r) - V.v i.castSucc (J r) =
      partialRow V i.castSucc (J r) := by simp [CradleScale.F,partialRow]
  unfold g
  rw [eq,show z (J r) = _ from if_pos k]
  linarith only [mul_le_mul_of_nonneg_left t pe]

end
end CradleResonance

namespace CradleResonance
open CradleCuts hiding P
open CradleScale Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x : Vec n} {e : ℝ}

theorem normalize {d : ℕ} {w z : Vec n} {p : ℝ[X]}
    (pw : ∀ i, 0 < w i) (px : ∀ i, 0 ≤ x i)
    (ne : near e w z) (se : e ≤ 1/100)
    (dp : p.natDegree ≤ d) (op : ort x w p d) (pp : E w (ev x p)=1) :
    ∃ q : ℝ[X], q.eval 0=1 ∧ q.natDegree ≤ d ∧ ort x z q d ∧ 0 < E z (ev x q) := by
  have lo (j) : w j ≤ 2*z j := by
    linarith only [(abs_le.mp (ne j)).2,pw j,mul_le_mul_of_nonneg_right se (pw j).le]
  have pz (i) : 0 ≤ z i := by linarith [lo i,pw i]
  obtain ⟨f,df,u⟩ := cradle_grid_projection (d:=d) x z pz p
  let q := p-f
  have dq : q.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le dp (by rcases df with r|r; simp [r];exact r.le))
  have hq : 0 < E z (ev x q) := by
    have h : E w (ev x q) = E w (ev x p)-2*proj x w p f+E w (ev x f) := by
      unfold q E ev proj
      rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [eval_sub];ring
    rw [ort_zero op f df,pp] at h
    linarith only [h,ec lo (ev x q),CradleScale.ep (fun i => (pw i).le) (ev x f)]
  have hn : q.eval 0 ≠ 0 := by
    intro hz
    obtain ⟨r,dr,eq⟩ := vanish (a:=0) dq (by simpa using hz)
    have t : proj x z q r=0 := ort_zero u r dr
    have m (i) : 0 ≤ z i*q.eval (x i)*r.eval (x i) := by
      rw [eq,add_zero]
      linarith only [mul_nonneg (mul_nonneg (pz i) (px i)) (sq_nonneg (r.eval (x i)))]
    apply hq.not_ge
    exact sum_nonpos fun i _ => by
      have s := single_le_sum (f:=fun j => z j*q.eval (x j)*r.eval (x j))
        (fun j _ => m j) (mem_univ i)
      change _ ≤ proj x z q r at s
      have v := mul_le_mul_of_nonneg_right (s.trans_eq t) (px i)
      rw [eq,add_zero] at v
      unfold ev;rw [eq,add_zero];linarith only [v]
  refine ⟨C (q.eval 0)⁻¹*q,by simp [hn],(natDegree_C_mul_le _ _).trans dq,?_,?_⟩
  · intro g dg
    have s : proj x z q g = 0 := u g dg
    rw [show proj x z (C (q.eval 0)⁻¹*q) g = (q.eval 0)⁻¹*proj x z q g by
      rw [proj,proj,mul_sum]
      exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_C];ring,s,mul_zero]
  have eq : E z (ev x (C (q.eval 0)⁻¹*q)) = E z (ev x q)/q.eval 0^2 := by
    rw [E,E,sum_div]
    exact sum_congr rfl fun _ _ => by simp only [ev,eval_mul,eval_C];field_simp
  rw [eq];exact div_pos hq (sq_pos_of_ne_zero hn)

theorem radius {m : ℕ} (hn : n+1=8*2^m+2) (i : Fin (n+1)) :
    grid i ≤ (1/((n:ℝ)+1))*2^(3*m+14) := by
  let N := (n:ℝ)+1
  have a : N=8*(2:ℝ)^m+2 := by unfold N;exact_mod_cast hn
  have p : 0<N := by unfold N;positivity
  have b : N ≤ 10*2^m := by linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=m)]
  have u : grid i ≤ 4*N^2 := by
    change N^2 * (2-2*_) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*theta i)) (sq_nonneg N)]
  refine u.trans ?_
  change 4*N^2 ≤ 1/N*2^(3*m+14)
  rw [div_mul_eq_mul_div,le_div_iff₀ p,pow_add,mul_comm 3 m,pow_mul]
  linarith only [pow_le_pow_left₀ p.le b 3,show 0 ≤ ((2:ℝ)^m)^3 by positivity]
end
end CradleResonance

open Polynomial CradleScale CradleResonance Finset

theorem cradle_odd_weight_logarithmic_instability {m n : ℕ} (hm : 1 ≤ m)
    (hn : n+1=8*2^m+2) {e : ℝ} (pe : 0 < e) (se : e ≤ 1/1000000) :
    ∃ (x z : Fin (n+1) → ℝ)
      (V : CradleCuts.Spectral x (fun _ => 1) (fun _ : Fin n => ((n:ℝ)+1)^2))
      (p q : Polynomial ℝ),
      StrictMono x ∧ x 0=0 ∧ (∀ j, j≠0 → 1 ≤ x j) ∧
      (∀ j, x j ≤ (1/((n:ℝ)+1))*2^(3*m+14)) ∧
      V.p 0=1/((n:ℝ)+1) ∧ CradleScale.near e V.p z ∧
      (∀ j : Fin (n+1), Even j.val → z j=V.p j) ∧
      p.eval 0=1 ∧ p.natDegree ≤ 2*2^m ∧ CradleScale.ort x V.p p (2*2^m) ∧
      CradleScale.E V.p (CradleScale.ev x p)=1 ∧
      q.eval 0=1 ∧ q.natDegree ≤ 2*2^m ∧ CradleScale.ort x z q (2*2^m) ∧
      0 < CradleScale.E z (CradleScale.ev x q) ∧
      e*m/128 ≤ Real.log (CradleScale.E z (CradleScale.ev x q)) := by
  obtain ⟨sm,⟨V⟩⟩ := CradleResonance.mb n
  let x : Fin (n+1) → ℝ := CradleResonance.grid
  let i : Fin n := ⟨2*2^m,by omega⟩
  have x0 : x 0=0 := by simp [x,CradleResonance.grid,CradleResonance.theta]
  have pw0 : V.p 0=1/((n:ℝ)+1) := by
    rw [eq_div_iff (by positivity),mul_comm]
    simpa [V.dc,nsmul_eq_mul] using V.complete 0 0
  obtain ⟨z,ne,even,est⟩ := CradleResonance.variation V i m hn rfl pe.le
  obtain ⟨p,_,p0,dp,op,ep0,eq,_,_,_,_,_,⟨K,dk,hk⟩,_⟩ := CradleEdge.polydata V i x0
  have ep : E V.p (ev x p) = 1 := by simpa using ep0
  have px (i) : 0 ≤ x i := x0 ▸ sm.monotone (Fin.zero_le i)
  obtain ⟨q,q0,dq,oq,pq⟩ := CradleResonance.normalize V.pp px ne (by linarith) dp op ep
  refine ⟨x,z,V,p,q,sm,x0,CradleResonance.floor,CradleResonance.radius hn,pw0,ne,even,p0,dp,op,ep,q0,dq,oq,pq,?_⟩
  have ker (f : ℝ[X]) (df : f.natDegree < i.val) : proj x V.p f K = f.eval 0 := by
    calc
      _ = (∑ j, V.p j*f.eval (x j)*CradleScale.F V i j) -
          ∑ j, V.p j*V.v i.castSucc j*f.eval (x j) := by
        rw [proj,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [hk];ring
      _ = _ := by rw [CradleEdge.represents V i f df.le,zero_poly V i.castSucc f df,sub_zero]
  have k := cradle_log_norm_first_variation sm.injective x0 CradleResonance.floor
    (fun j => (V.pp j).le) pe.le (by linarith) ne dp dq p0 q0 op oq
    (show 0 < E V.p (ev x p) by rw [ep];norm_num) pq dk ker (by positivity)
    (by rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]) (CradleResonance.radius hn)
    (fun _ => by rw [ep,pw0,mul_one])
  have g : E z (ev x p)-1 + 2*(∑ j, (z j-V.p j)*p.eval (x j)*K.eval (x j)) =
      ∑ j, (z j-V.p j)*V.v i.castSucc j*(2*CradleScale.F V i j - V.v i.castSucc j) := by
    rw [show E z (ev x p)-1=E z (ev x p)-E V.p (ev x p) by rw [ep],
      E,E,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hk,eq]; rw [show p.eval (x j)=V.v i.castSucc j from congrFun eq j];ring
  dsimp only at k
  rw [ep,div_one,div_one,g] at k
  push_cast at k
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left se pe.le) (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [est,(abs_le.mp k).1,t,mul_le_mul_of_nonneg_left h (sq_nonneg e),
    mul_pos pe (show 0 < (m:ℝ) by linarith)]
