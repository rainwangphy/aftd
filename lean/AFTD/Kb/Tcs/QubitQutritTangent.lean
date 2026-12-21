import AFTD.Prelude
import AFTD.Kb.Tcs.QubitThreeScoreSupport
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound

/-!
# qubit_qutrit_tangent

Topic: quantum   Node: 72b20ea0b026

Provenance: helper lemma. Step toward the three-outcome lower bound qubit_center_readout in OP-4063. Related work includes arXiv:2612.14414 on rank-two scalar compressions.

Let E be three Hermitian 3 by 3 matrices with real leading blocks Cᵢ = [[aᵢ,yᵢ],[yᵢ,bᵢ]], coupling columns kᵢ′=(kᵢ,jᵢ) and real bottom entries dᵢ. Suppose hᵢ > 0, hᵢ² = aᵢbᵢ−yᵢ² and the sum of hᵢ equals the free coherence of E. For every complex unit vector v=(c,s), the sum of (−s,c) adj(Cᵢ) kᵢ′ / hᵢ vanishes. The sum of (Re((v* Cᵢ v)dᵢ−|v* kᵢ′|²)−hᵢ²)/hᵢ is nonpositive.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace QutritTilt
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def mat (a b y d : ℝ) (k j : ℂ) : Three :=
  !![(a:ℂ),y,k;y,b,j;conj k,conj j,d]

def pair (c s w z : ℂ) : Pair :=
  !![c,-conj s*w;s,conj c*w;0,z]

def coef (a b y : ℝ) (k j c s : ℂ) : ℂ :=
  -s*((b:ℂ)*k-y*j)+c*((a:ℂ)*j-y*k)

def out (a b y d : ℝ) (k j c s : ℂ) : ℂ :=
  (conj c*c*a+conj s*s*b+(conj c*s+conj s*c)*y)*d -
  (conj c*k+conj s*j)*(c*conj k+s*conj j)

lemma expansion (a b y d : ℝ) (k j c s w z : ℂ) (hs : conj c*c+conj s*s=1) :
    ((pair c s w z)ᴴ * mat a b y d k j * pair c s w z).det =
      (conj w*w)*((a:ℂ)*b-(y:ℂ)^2) + (conj w*z)*coef a b y k j c s +
        conj ((conj w*z)*coef a b y k j c s) + (conj z*z)*out a b y d k j c s := by
  let N := conj c*c+conj s*s
  have hn : N = 1 := hs
  have e : ((pair c s w z)ᴴ * mat a b y d k j * pair c s w z).det =
      N^2 * ((conj w*w)*((a:ℂ)*b-(y:ℂ)^2)) + N*((conj w*z)*coef a b y k j c s) +
        N*conj ((conj w*z)*coef a b y k j c s) + (conj z*z)*out a b y d k j c s := by
    simp [N,pair,mat,coef,out,det_fin_two,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [e,hn]
  ring

lemma pairIso (c s w z : ℂ) (h : conj c*c+conj s*s=1)
    (g : conj w*w+conj z*z=1) : (pair c s w z).Isometry := by
  unfold Matrix.Isometry
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [pair,Matrix.mul_apply,Fin.sum_univ_three] <;> try ring1
  · linear_combination h
  · linear_combination (conj w*w)*h + g

lemma sphereLift (x y z : ℝ) (h : x^2+y^2+z^2=z) :
    ∃ u v : ℂ, conj u*u = ((1-z:ℝ):ℂ) ∧ conj v*v = (z:ℂ) ∧
      conj u*v = (⟨x,y⟩ : ℂ) := by
  have h0 : 0 ≤ z := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
  rcases h0.eq_or_lt with hz|hz
  · subst z
    have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith
    exact ⟨1,0,by simp,by simp,by apply Complex.ext <;> simp [hx,hy]⟩
  let t := Real.sqrt z
  have ht : t^2=z := Real.sq_sqrt h0
  have hp : 0 < t := Real.sqrt_pos.mpr hz
  refine ⟨(⟨x/t,-y/t⟩ : ℂ),t,?_,?_,?_⟩
  · apply Complex.ext <;> simp <;> field_simp <;> nlinarith
  · simp [← pow_two]; exact_mod_cast ht
  · apply Complex.ext <;> simp <;> field_simp

def loss (a b y d h : ℝ) (k j c s : ℂ) := (out a b y d k j c s).re-h^2

lemma score (a b y d h : ℝ) (k j c s w z : ℂ) (hs : conj c*c+conj s*s=1)
    (hh : h^2=a*b-y^2)
    (p q r : ℝ) (hw : conj w*w=((1-r:ℝ):ℂ)) (hz : conj z*z=(r:ℂ))
    (he : conj w*z=(⟨p,q⟩:ℂ)) :
    ((pair c s w z)ᴴ * mat a b y d k j * pair c s w z).det.re =
      h^2+p*(2*(coef a b y k j c s).re)+q*(-2*(coef a b y k j c s).im)+
        r*loss a b y d h k j c s := by
  rw [expansion _ _ _ _ _ _ _ _ _ _ hs,hw,hz,he,
    show (a:ℂ)*b-(y:ℂ)^2=(↑(h^2):ℂ) by exact_mod_cast hh.symm]
  simp [loss,-Complex.ofReal_pow]
  ring

end
end QutritTilt
open QutritTilt

theorem qubit_qutrit_tangent (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (a b y d h : Fin 3 → ℝ) (k j : Fin 3 → ℂ)
    (he : ∀ i, E i = !![(a i:ℂ), y i, k i; y i, b i, j i; conj (k i), conj (j i), d i])
    (hp : ∀ i, 0 < h i) (hh : ∀ i, h i^2=a i*b i-y i^2)
    (hm : (∑ i, h i) = qubit_measurement_coherence E false)
    (c s : ℂ) (hc : conj c*c+conj s*s=1) :
    (∑ i, (-s*((b i:ℂ)*k i-y i*j i)+c*((a i:ℂ)*j i-y i*k i))/(h i:ℂ))=0 ∧
    (∑ i, (((conj c*c*a i+conj s*s*b i+(conj c*s+conj s*c)*y i)*d i -
      (conj c*k i+conj s*j i)*(c*conj (k i)+s*conj (j i))).re-h i^2) / h i) ≤ 0 := by
  let L := fun i => coef (a i) (b i) (y i) (k i) (j i) c s
  let D := fun i => loss (a i) (b i) (y i) (d i) (h i) (k i) (j i) c s
  have test (p q r : ℝ) (hr : p^2+q^2+r^2=r) :
      (∑ i, Real.sqrt (h i^2+p*(2*(L i).re)+q*(-2*(L i).im)+r*D i)) ≤ ∑ i, h i := by
    obtain ⟨w,z,hw,hz,hz'⟩ := sphereLift p q r hr
    have hi := pairIso c s w z hc (by rw [hw,hz];push_cast;ring)
    rw [hm]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (ReadAround.valueLe E false _ hi (by simp))
    intro i _
    rw [he]
    exact congrArg Real.sqrt (score _ _ _ _ _ _ _ _ _ _ _ hc (hh i) p q r hw hz hz').symm
  obtain ⟨hr,hi,hd⟩ := qubit_three_score_support h (fun i => 2*(L i).re)
    (fun i => -2*(L i).im) D hp test
  refine ⟨?_,hd⟩
  change (∑ i, L i/(h i:ℂ))=0
  simp only [mul_div_assoc,← Finset.mul_sum] at hr hi
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.div_ofReal_re,Complex.zero_re]
    linarith only [hr]
  · simp only [Complex.im_sum,Complex.div_ofReal_im,Complex.zero_im]
    linarith only [hi]
