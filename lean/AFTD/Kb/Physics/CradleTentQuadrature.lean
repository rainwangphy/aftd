import AFTD.Prelude
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_tent_quadrature

Topic: classical_mechanics   Node: 20aa291f91df

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Use the square of a Fourier sum with tent coefficients, a discrete form of the classical Jackson kernel. Reuse the finite Fourier orthogonality in cradle_reflected_wave_fit. Multiplication by a chord takes one difference of the tent. Expand the squared modulus with the two Chebyshev families.

On 2M+1 equally spaced angular nodes with M≥1 there are nonnegative weights of unit total at each angle x such that the weighted mean squared chord distance to x is at most 24/M². Any linear combination of these weights with real coefficients is P(cos x)+Q(cos x)sin x with real polynomials of degrees at most 2M and less than 2M, respectively.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleTent
open Finset Real CradleFit
open CradleCard hiding I card
open scoped ComplexConjugate
noncomputable section
lemma power (M : ℕ) (c : ℤ → ℂ) :
    (∑ k ∈ J M, ‖∑ j ∈ J M, c j*mat M k j‖^2) = K M * ∑ j ∈ J M, ‖c j‖^2 := by
  have iso (i : ℤ) (hi : i ∈ J M) (j : ℤ) (hj : j ∈ J M) :
      (∑ k ∈ J M, mat M k i*conj (mat M k j)) = if i=j then (↑(K M):ℂ) else 0 := by
    have eq (k : ℤ) : mat M k i*conj (mat M k j)=E (((i:ℝ)-j)*((k:ℝ)/K M)) := by
      rw [mat,mat,←Complex.inv_eq_conj (en _),sub_mul,esub,←div_eq_mul_inv]
    simp_rw [eq]
    split_ifs with h
    · simp [h,ez,cardJ,K]
    exact fourier hi hj h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj',
    map_sum,map_mul,sum_mul,mul_sum]
  have p (k i j : ℤ) : c i*mat M k i*(conj (c j)*conj (mat M k j)) =
      c i*conj (c j)*(mat M k i*conj (mat M k j)) := by ring
  simp_rw [p]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [sum_eq_single_of_mem i hi]
  · rw [iso i hi i hi,if_pos rfl]
    ring
  intro j hj h
  rw [iso j hj i hi,if_neg h,mul_zero]

def char (x : ℝ) := Complex.exp (↑x*Complex.I)
def angle (M : ℕ) (k : ℤ) := 2*Real.pi*((k:ℝ)/K M)
def tent (M : ℕ) (j : ℤ) := max ((M:ℝ)-|(j:ℝ)|) 0
def wave (v : ℤ → ℝ) (M : ℕ) (x : ℝ) :=
  ∑ j ∈ J M, (v j : ℂ)*char (j*x)
def denom (M : ℕ) := K M * ∑ j ∈ J M, tent M j ^ 2
def W (M : ℕ) (x : ℝ) (k : ℤ) :=
  ‖wave (tent M) M (x+angle M k)‖^2/denom M

lemma norm (x : ℝ) : ‖char x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma chadd (x y : ℝ) : char (x+y)=char x*char y := by
  simp [char,add_mul,Complex.exp_add]
lemma orth (v : ℤ → ℝ) (M : ℕ) (x : ℝ) :
    (∑ k ∈ J M, ‖wave v M (x+angle M k)‖^2) = K M * ∑ j ∈ J M, v j ^ 2 := by
  have eq (k j : ℤ) : (v j:ℂ)*char (j*(x+angle M k)) =
      (v j:ℂ)*char (j*x)*mat M k j := by
    rw [mul_add,chadd,← mul_assoc]
    have hc : (j:ℝ)*angle M k = 2*Real.pi*(j*((k:ℝ)/K M)) := by unfold angle; ring
    rw [hc];rfl
  simp only [wave,eq]
  rw [power M (fun j => (v j:ℂ)*char (j*x))]
  simp only [norm_mul,norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma bottom (M : ℕ) :
    (M:ℝ)^3 ≤ 8*∑ j ∈ J M, tent M j ^ 2 := by
  let s := range (M/2+1)
  have h : (∑ j ∈ s, ((M:ℝ)/2)^2) ≤ ∑ j ∈ J M, tent M j ^ 2 := by
    apply le_trans (b:=∑ j ∈ s, tent M j ^ 2)
    · apply sum_le_sum
      intro j hj
      have hj' : 2*(j:ℝ) ≤ M := by
        exact_mod_cast (show 2*j ≤ M by unfold s at hj;rw [mem_range] at hj;omega)
      apply pow_le_pow_left₀ (by positivity)
      unfold tent
      apply le_max_of_le_left
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      linarith
    rw [← Finset.sum_image (g:=fun j : ℕ => (j:ℤ)) (f:=fun j => tent M j ^ 2)
      (by exact Set.injOn_of_injective Int.ofNat_injective)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    unfold s at hi
    rw [mem_range] at hi
    rw [J,CradleCard.I,mem_Icc]
    omega
  rw [sum_const,nsmul_eq_mul] at h
  have he : (M:ℝ) ≤ 2*(s.card:ℝ) := by
    exact_mod_cast (show M ≤ 2*s.card by simp [s]; omega)
  linarith only [h,mul_le_mul_of_nonneg_right he (sq_nonneg (M:ℝ))]
  
lemma denpos {M : ℕ} (pm : 1 ≤ M) : 0 < denom M := by
  have pos : 0 < (M:ℝ) := by positivity
  exact mul_pos (kp _) (by linarith [bottom M,pow_pos pos 3])

def diff (M : ℕ) (j : ℤ) := tent M (j-1)-tent M j

lemma diff_wave (M : ℕ) (x : ℝ) :
    (char x-1)*wave (tent M) M x = wave (diff M) M x := by
  have ee : char x * wave (tent M) M x =
      ∑ j ∈ J M, (tent M (j-1):ℂ)*char (j*x) := by
    rw [wave,mul_sum]
    have ha : (M:ℤ) ∈ J M := by simp only [J,CradleCard.I,mem_Icc]; omega
    have hb : -(M:ℤ) ∈ J M := by simp only [J,CradleCard.I,mem_Icc]; omega
    rw [← add_sum_erase _ _ ha,← add_sum_erase _ (fun j => (tent M (j-1):ℂ)*char (j*x)) hb]
    have h₁ : tent M M = 0 := by simp [tent]
    have h₂ : tent M (-(M:ℤ)-1) = 0 := by
      unfold tent
      rw [Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one,abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
    rw [h₁,h₂,Complex.ofReal_zero,zero_mul,mul_zero,zero_mul,zero_add,zero_add]
    apply sum_bij (fun j _ => j+1)
    · intro j hj; simp only [mem_erase,J,CradleCard.I,mem_Icc] at *; omega
    · intro j _ k _ h; omega
    · intro j hj
      simp only [mem_erase,J,CradleCard.I,mem_Icc] at hj
      exact ⟨j-1,by simp only [mem_erase,J,CradleCard.I,mem_Icc];omega,by omega⟩
    intro j _
    rw [add_sub_cancel_right,Int.cast_add,Int.cast_one,add_mul,one_mul,chadd]
    ring
  rw [sub_mul,one_mul,ee]
  simp only [wave,diff,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma variance {M : ℕ} (pm : 1 ≤ M) (x : ℝ) :
    (M:ℝ)^2 * (∑ k ∈ J M, W M x k * ‖char x-char (-angle M k)‖^2) ≤ 24 := by
  have ht (j : ℤ) : |diff M j| ≤ 1 := by
    unfold diff tent
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left]
    apply (abs_abs_sub_abs_le _ _).trans
    push_cast
    rw [sub_sub_cancel,abs_one]
  have hs : ∑ j ∈ J M, diff M j ^ 2 ≤ K M := by
    have hu (j : ℤ) : diff M j ^ 2 ≤ 1 := by nlinarith [sq_abs (diff M j),ht j,abs_nonneg (diff M j)]
    simpa [cardJ,K] using sum_le_sum (s:=J M) (fun i _ => hu i)
  have he (k : ℤ) : W M x k * ‖char x-char (-angle M k)‖^2 =
      ‖wave (diff M) M (x+angle M k)‖^2/denom M := by
    have eq : ‖char x-char (-angle M k)‖=‖char (x+angle M k)-1‖ := by
      rw [← mul_one ‖_‖,← norm (angle M k),← norm_mul,sub_mul,← chadd,← chadd,neg_add_cancel]
      simp [char]
    rw [W,eq,←diff_wave,norm_mul,mul_pow]
    ring
  simp_rw [he]
  rw [← sum_div,orth,← mul_div_assoc,div_le_iff₀ (denpos pm)]
  unfold denom
  have he' : (M:ℝ) ≥ 1 := by exact_mod_cast pm
  have hu : K M ≤ 3*M := by unfold K;linarith
  have hk := kp M
  have hy := mul_le_mul_of_nonneg_left (hs.trans hu) (sq_nonneg (M:ℝ))
  have hz : (M:ℝ)^2 * (∑ j ∈ J M, diff M j ^ 2) ≤
      24*(∑ j ∈ J M, tent M j ^ 2) := by linarith only [hy,bottom M]
  linarith only [mul_le_mul_of_nonneg_left hz hk.le]

end
end CradleTent

namespace CradleTent
open Finset Real CradleFit Polynomial Polynomial.Chebyshev
open CradleCard hiding I card
open scoped ComplexConjugate
noncomputable section

def realizable (n : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ P Q : Polynomial ℝ, P.natDegree ≤ n ∧ Q.natDegree < n ∧
    ∀ x, g x = P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x

lemma combine {ι : Type} {n : ℕ} (hn : 0 < n) (s : Finset ι)
    (g : ι → ℝ → ℝ) (h : ∀ i ∈ s, realizable n (g i)) :
    realizable n (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simpa using hn,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,Q,p,q,e⟩ := h i (mem_insert_self _ _)
    obtain ⟨R,S,r,t,f⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨P+R,Q+S,(natDegree_add_le _ _).trans (max_le p r),
      (natDegree_add_le _ _).trans_lt (max_lt q t),?_⟩
    intro x
    dsimp only
    rw [sum_insert hi,e,eval_add,eval_add]
    specialize f x
    linarith

lemma scale {n : ℕ} {g : ℝ → ℝ} (a : ℝ) (h : realizable n g) :
    realizable n (fun x => a*g x) := by
  obtain ⟨P,Q,p,q,e⟩ := h
  refine ⟨C a*P,C a*Q,(natDegree_C_mul_le _ _).trans p,(natDegree_C_mul_le _ _).trans_lt q,?_⟩
  intro x
  dsimp only
  rw [e,eval_mul,eval_mul,eval_C]
  ring

lemma mode {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : j.natAbs ≤ n) (t : ℝ) :
    realizable n (fun x => Real.cos ((j:ℝ)*(x+t))) := by
  refine ⟨C (Real.cos (j*t))*T ℝ j,C (-Real.sin (j*t))*U ℝ (j-1),
    (natDegree_C_mul_le _ _).trans ?_,(natDegree_C_mul_le _ _).trans_lt ?_,?_⟩
  · rw [natDegree_T]; exact hj
  · rw [natDegree_U,sub_add_cancel]; omega
  intro x
  dsimp only
  rw [mul_add,Real.cos_add,eval_mul,eval_C,T_real_cos,eval_mul,eval_C,mul_assoc (-Real.sin _),
    U_real_cos,Int.cast_sub,Int.cast_one,sub_add_cancel]
  ring

lemma square (v : ℤ → ℝ) (M : ℕ) (x : ℝ) :
    ‖wave v M x‖^2 = ∑ i ∈ J M, ∑ j ∈ J M, (v i*v j)*Real.cos (((i-j:ℤ):ℝ)*x) := by
  let y (j : ℤ) := (v j:ℂ)*char (j*x)
  have h (i j : ℤ) : (y i * conj (y j)).re = (v i*v j)*Real.cos (((i-j:ℤ):ℝ)*x) := by
    have eq : y i*conj (y j) = (↑(v i*v j):ℂ)*char (((i-j:ℤ):ℝ)*x) := by
      unfold y
      rw [map_mul,Complex.conj_ofReal,←Complex.inv_eq_conj (norm _),
        Complex.ofReal_mul,Int.cast_sub,sub_mul,sub_eq_add_neg,chadd]
      rw [show char (-((j:ℝ)*x)) = (char ((j:ℝ)*x))⁻¹ by simp [char,Complex.exp_neg]]
      ring
    rw [eq,Complex.re_ofReal_mul,char,Complex.exp_ofReal_mul_I_re]
  have eq := congrArg Complex.re (Complex.mul_conj' (∑ i ∈ J M, y i))
  simp only [map_sum,mul_sum,sum_mul,Complex.re_sum,h,←Complex.ofReal_pow,Complex.ofReal_re] at eq
  rw [sum_comm] at eq
  exact eq.symm

lemma polynomial {M : ℕ} (pm : 1 ≤ M) (f : ℤ → ℝ) :
    realizable (2*M) (fun x => ∑ k ∈ J M, f k*W M x k) := by
  have hm : 0 < 2*M := by omega
  apply combine hm
  intro k _
  apply scale
  simp only [W,square,div_eq_inv_mul]
  apply scale
  apply combine hm
  intro i hi
  apply combine hm
  intro j hj
  apply scale
  apply mode hm
  simp only [J,CradleCard.I,mem_Icc] at hi hj
  omega

end
end CradleTent

theorem cradle_tent_quadrature (M : ℕ) (pm : 1 ≤ M) :
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let y := fun k : ℤ => -(2*Real.pi*((k:ℝ)/(2*M+1)))
    let E := fun x : ℝ => Complex.exp (↑x*Complex.I)
    ∃ w : ℝ → ℤ → ℝ,
      (∀ x k, 0 ≤ w x k) ∧
      (∀ x, ∑ k ∈ J, w x k = 1) ∧
      (∀ x, (M:ℝ)^2 * (∑ k ∈ J, w x k * ‖E x-E (y k)‖^2) ≤ 24) ∧
      ∀ f : ℤ → ℝ, ∃ P Q : Polynomial ℝ, P.natDegree ≤ 2*M ∧ Q.natDegree < 2*M ∧
        ∀ x, (∑ k ∈ J, f k*w x k) =
          P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x := by
  intro J y E
  have pd := CradleTent.denpos pm
  refine ⟨CradleTent.W M,fun x k => div_nonneg (sq_nonneg _) pd.le,
    ?_,CradleTent.variance pm,CradleTent.polynomial pm⟩
  intro x
  change (∑ k ∈ CradleFit.J M, CradleTent.W M x k) = 1
  unfold CradleTent.W
  rw [← sum_div,CradleTent.orth]
  exact div_self pd.ne'
