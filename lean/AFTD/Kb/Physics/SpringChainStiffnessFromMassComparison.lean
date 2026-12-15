import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_stiffness_from_mass_comparison

Topic: classical_mechanics   Node: 8f2d9a143f1c

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Given two free chain spectral systems V,W with squared frequencies x,y starting at zero and symmetric masses m,M and symmetric stiffnesses k,K, let a,b,c>0 with c W.p₀ ∏_{j>0} yⱼ=V.p₀ ∏_{j>0} xⱼ. Suppose the squared norms of every real polynomial of degree at most n/2 on x with V.p and y with c W.p compare within a factor b in both directions. If m and M/c compare pointwise within a factor a in both directions, then k and K/c compare pointwise within a factor ab in both directions.
-/

namespace CradleLeading
open CradleScale Finset Polynomial
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x m y M : Vec n} {k K : Fin n → ℝ}
    {a b c : ℝ} (V : Spectral x m k) (W : Spectral y M K)

def r (V : Spectral x m k) (i : Fin (n+1)) := ∑ j, V.p j*V.v i j*(x j)^i.val
def H (V : Spectral x m k) (c : ℝ) (i) := c*m i*(r V i)^2

theorem init : m 0*r V 0 = 1 := by
  have t : r V 0 = 1/m 0 := by simpa [r,V.init] using V.orth 0 0
  rw [t,mul_div_cancel₀ _ (V.hm _).ne']

theorem move (i : Fin n) :
    m i.succ*r V i.succ = -k i*r V i.castSucc := by
  calc
    _ = ∑ a, spring_chain_stiffness k i.succ a * (∑ j, V.p j*V.v a j*x j^i.val) := by
      simp only [r,mul_sum]
      rw [sum_comm (f:=fun a j => spring_chain_stiffness k i.succ a*(V.p j*V.v a j*x j^i.val))]
      refine sum_congr rfl fun j _ => ?_
      have e : ∑ a, spring_chain_stiffness k i.succ a*(V.p j*V.v a j*x j^i.val) =
          (∑ a, spring_chain_stiffness k i.succ a*V.v a j)*(V.p j*x j^i.val) := by
        rw [sum_mul];exact sum_congr rfl fun _ _ => by ring
      rw [e,V.col,Fin.val_succ];ring
    _ = _ := by
      rw [sum_eq_single_of_mem i.castSucc (mem_univ _),CradleCuts.mirror,adj]
      · rfl
      intro a _ ne
      by_cases q : i.val < a.val
      · rw [zero_moment V i.val a q,mul_zero]
      have y : a.val+1 < i.succ.val := by
        rw [ne_eq,Fin.ext_iff,Fin.val_castSucc] at ne
        rw [Fin.val_succ];omega
      rw [CradleCuts.mirror,far _ _ _ y,zero_mul]

theorem nonzero (i) : r V i≠0 := by
  induction i using Fin.induction with
  | zero => exact right_ne_zero_of_mul (by rw [init];norm_num)
  | succ i ih =>
    apply right_ne_zero_of_mul (a:=m i.succ)
    rw [move];exact mul_ne_zero (neg_ne_zero.mpr (V.hk _).ne') ih

theorem positive (i) (pc : 0<c) : 0<H V c i :=
  mul_pos (mul_pos pc (V.hm i)) (sq_pos_of_ne_zero (nonzero V i))

theorem step (c) (i : Fin n) :
    (k i)^2*H V c i.castSucc=H V c i.succ*m i.succ*m i.castSucc := by
  unfold H
  linear_combination -c*m i.castSucc*congrArg (fun x : ℝ => x^2) (move V i)

theorem endval (x0 : x 0=0) : (∏ i, m i)*(r V (Fin.last n))^2 =
    (∏ j, k j)*V.p 0*CradleWave.P x := by
  have det := CradleMean.determinant V x0
  have z : (∑ i, m i)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
  have mp : 0 < ∏ i, m i := prod_pos fun i _ => V.hm i
  have aux : (∏ i, m i)*(V.p 0*CradleWave.P x)=∏ j, k j := by
    unfold CradleWave.P
    linear_combination -V.p 0*det + (∏ j, k j)*z
  have prod : (∏ i, m i)*r V (Fin.last n)=(-1:ℝ)^n*∏ j, k j := by
    have h := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => move V i)
    rw [prod_mul_distrib,prod_mul_distrib,prod_neg,card_univ,Fintype.card_fin] at h
    apply mul_right_cancel₀ (show (∏ i : Fin n, r V i.castSucc) ≠ 0 from
      prod_ne_zero_iff.mpr (fun i _ => nonzero V _))
    have p : (∏ i : Fin n, r V i.castSucc)*r V (Fin.last n) =
        r V 0*(∏ i : Fin n, r V i.succ) := by rw [←Fin.prod_univ_castSucc,Fin.prod_univ_succ]
    rw [Fin.prod_univ_succ]
    linear_combination m 0*(∏ i : Fin n, m i.succ)*p +
      m 0*r V 0*h + ((-1:ℝ)^n*(∏ j, k j)*(∏ i : Fin n, r V i.castSucc))*init V
  apply mul_left_cancel₀ mp.ne'
  have q := congrArg (fun t : ℝ => t^2) prod
  have ns : ((-1:ℝ)^n)^2 = 1 := by rw [←pow_mul,mul_comm n (2:ℕ),pow_mul];norm_num
  simp only [mul_pow,ns,one_mul] at q
  linear_combination q - (∏ j, k j)*aux

theorem reverse (x0 : x 0=0) (mm : ∀ i, m i.rev=m i) (km : ∀ i, k i.rev=k i)
    (c : ℝ) (i) : H V c i*H V c i.rev=(c*(V.p 0*CradleWave.P x))^2 := by
  induction i using Fin.induction with
  | zero =>
    have mf : m (Fin.last n)=m 0 := by simpa using mm 0
    rw [Fin.rev_zero,H,H,mf]
    have mp : 0 < ∏ i, m i := prod_pos fun i _ => V.hm i
    have z : (∑ i, m i)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
    have det := CradleMean.determinant V x0
    have aux : (∏ i, m i)*(V.p 0*CradleWave.P x)=∏ j, k j := by
      unfold CradleWave.P
      linear_combination -V.p 0*det + (∏ j, k j)*z
    have t : (r V (Fin.last n))^2=(V.p 0*CradleWave.P x)^2 := by
      apply mul_left_cancel₀ mp.ne'
      linear_combination endval V x0 - (V.p 0*CradleWave.P x)*aux
    rw [t];linear_combination (c*(V.p 0*CradleWave.P x))^2 *
      (m 0*r V 0+1)*init V
  | succ i ih =>
    rw [←ih]
    have a := step V c i
    have b := step V c i.rev
    rw [km,←Fin.rev_castSucc,←Fin.rev_succ,mm,mm] at b
    apply mul_left_cancel₀ (sq_pos_of_pos (V.hk i)).ne'
    linear_combination H V c i.succ*b - H V c i.castSucc.rev*a

theorem value (i : Fin (n+1)) (p : ℝ[X]) (d : p.natDegree ≤ i.val) :
    (∑ j, V.p j*V.v i j*p.eval (x j))=p.coeff i.val*r V i := by
  simp_rw [eval_eq_sum_range (p:=p),mul_sum]
  rw [sum_comm,sum_eq_single i.val]
  · rw [r,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro l hl ne
    have z := zero_moment V l i (by have := mem_range.mp hl;omega)
    rw [←mul_zero (p.coeff l),←z,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro hi
    have h := mt mem_range.mpr hi
    have y := coeff_eq_zero_of_natDegree_lt (p:=p) (show p.natDegree < i.val by omega)
    simp [y]

theorem compare {d f : ℝ} (_pd : 0 < d) (pf : 0 < f)
    (bd : ∀ p : ℝ[X], 2*p.natDegree ≤ n →
      f*E W.p (ev y p) ≤ b*(d*E V.p (ev x p)))
    (i : Fin (n+1)) (hi : 2*i.val ≤ n) :
    H W f i ≤ b*H V d i := by
  obtain ⟨P,u,e⟩ := CradleScale.rows V
  obtain ⟨Q,v,h⟩ := CradleScale.rows W
  have ep : E V.p (ev x (P i))=1/m i := by
    simp only [E,ev,e,pow_two,←mul_assoc,V.orth,if_true]
  have eq : E W.p (ev y (Q i))=1/M i := by
    simp only [E,ev,h,pow_two,←mul_assoc,W.orth,if_true]
  have r1 := value V i (P i) (u i)
  simp only [e,V.orth,if_true] at r1
  have r2 : proj y W.p (Q i) (P i)=(P i).coeff i.val*r W i := by
    simp only [proj,h];exact value W i (P i) (u i)
  have z := CradleDrift.inner (x:=y) (fun j => (W.pp j).le) (Q i) (P i)
  rw [eq,r2,sq_abs] at z
  have a := bd (P i) (by have := u i;omega)
  rw [ep] at a
  have t : (P i).coeff i.val = (1/m i)/r V i := (eq_div_iff (nonzero V i)).mpr r1.symm
  rw [t] at z
  have mp := V.hm i
  have Mp := W.hm i
  have rr := nonzero V i
  field_simp at z a
  rw [div_le_iff₀ (sq_pos_of_ne_zero rr)] at z
  unfold H
  linarith only [mul_le_mul_of_nonneg_left z pf.le,
    mul_le_mul_of_nonneg_right a (show 0 ≤ m i * r V i ^ 2 by positivity)]

theorem complete {d f : ℝ} (pd : 0 < d) (pf : 0 < f) (_pb : 0 < b)
    (prod : ∀ i, H V d i*H V d i.rev=H W f i*H W f i.rev)
    (lo : ∀ i : Fin (n+1), 2*i.val≤n → H V d i ≤ b*H W f i)
    (hi : ∀ i : Fin (n+1), 2*i.val≤n → H W f i ≤ b*H V d i)
    (i : Fin (n+1)) : H V d i ≤ b*H W f i := by
  by_cases y : 2*i.val≤n
  · exact lo i y
  have x := hi i.rev (by rw [Fin.val_rev];omega)
  apply le_of_mul_le_mul_right _ (positive V i.rev pd)
  rw [prod]
  linarith only [mul_le_mul_of_nonneg_left x (positive W i pf).le]

theorem force {d f : ℝ} (pd : 0 < d) (pf : 0 < f) (pb : 0 < b) (pa : 0 < a)
    (lo : ∀ i, H V d i ≤ b*H W f i)
    (hi : ∀ i, H W f i ≤ b*H V d i)
    (mass : ∀ i, M i ≤ a*m i)
    (i : Fin n) : K i ≤ a*b*k i := by
  apply le_of_sq_le_sq _ (by have := V.hk i;positivity)
  apply le_of_mul_le_mul_right _ (positive V i.castSucc pd)
  calc
    _ ≤ (K i)^2*(b*H W f i.castSucc) :=
      mul_le_mul_of_nonneg_left (lo _) (sq_nonneg _)
    _ = b*(H W f i.succ*M i.succ*M i.castSucc) := by rw [←step];ring
    _ ≤ b*(b*H V d i.succ*(a*m i.succ)*(a*m i.castSucc)) := by
      have z := positive W i.succ pf
      have s := W.hm i.succ
      have t := W.hm i.castSucc
      have w := positive V i.succ pd
      have g := V.hm i.succ
      gcongr
      · exact hi _
      · exact mass _
      · exact mass _
    _ = _ := by linear_combination -(a*b)^2*step V d i

end
end CradleLeading

open CradleScale CradleLeading
set_option maxHeartbeats 2000000

theorem spring_chain_stiffness_from_mass_comparison {n : ℕ}
    {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {a b c : ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0=0) (y0 : y 0=0)
    (mm : ∀ i, m i.rev=m i) (MM : ∀ i, M i.rev=M i)
    (kk : ∀ i, k i.rev=k i) (KK : ∀ i, K i.rev=K i)
    (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (scale : c*(W.p 0*CradleWave.P y)=V.p 0*CradleWave.P x)
    (energy : ∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      CradleScale.E V.p (CradleScale.ev x f) ≤ b*(c*CradleScale.E W.p (CradleScale.ev y f)) ∧
      c*CradleScale.E W.p (CradleScale.ev y f) ≤ b*CradleScale.E V.p (CradleScale.ev x f))
    (mass : ∀ i, m i ≤ a*(M i/c) ∧ M i/c ≤ a*m i)
    (i : Fin n) : k i ≤ a*b*(K i/c) ∧ K i/c ≤ a*b*k i := by
  have po : 0 < (1:ℝ) := by norm_num
  have h (j) : H V 1 j*H V 1 j.rev=H W c j*H W c j.rev := by
    rw [CradleLeading.reverse V x0 mm kk,CradleLeading.reverse W y0 MM KK,scale,one_mul]
  have lo := CradleLeading.compare W V pc po (b:=b) (fun p d => by simpa using (energy p d).1)
  have hi := CradleLeading.compare V W po pc (b:=b) (fun p d => by simpa using (energy p d).2)
  have a1 := CradleLeading.complete V W po pc pb h lo hi
  have a2 := CradleLeading.complete W V pc po pb (fun i => (h i).symm) hi lo
  have l := CradleLeading.force W V pc po pb (div_pos pa pc)
    a2 a1 (fun j => by rw [div_mul_eq_mul_div,mul_div_assoc];exact (mass j).1) i
  have r := CradleLeading.force V W po pc pb (mul_pos pa pc)
    a1 a2 (fun j => by rw [mul_right_comm];exact (div_le_iff₀ pc).mp (mass j).2) i
  constructor
  · exact l.trans_eq (by ring)
  rw [div_le_iff₀ pc]
  exact r.trans_eq (by ring)
