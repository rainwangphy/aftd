import AFTD.Prelude
import AFTD.Kb.Physics.CczFlowerRandomizedNegativity
import AFTD.Kb.Physics.BipartiteNegativity
import AFTD.Kb.Tcs.MatrixTraceNorm
import AFTD.Kb.Tcs.MatrixTraceNormUnitaryConj

/-!
# ccz_flower_negativity_sandwich

Topic: quantum_mechanics   Node: 474b37d83266

Provenance: helper lemma. OP-2949, IN-1493. Finite bounds for the central-cut negativity of the randomized flower family of arXiv:2506.20075 Section VIII. The rank-one correction and test vector were checked numerically in experiment 73884.

For every natural number m and every real 0 ≤ p ≤ 1, put t = (1−p+p²)^m. The central-cut negativity of the randomized CCZ flower is at most √t/2 and at least √t/2 − ((1−p/2)^m)²/(4t) − (1−3p/4)^m/4.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace FlowerCut
noncomputable section
set_option maxHeartbeats 2800000
variable {I : Type*} [Fintype I] [DecidableEq I]
def diagR (d : I → ℝ) : Matrix I I ℂ := diagonal fun i => (d i : ℂ)
lemma dnorm (d : I → ℝ) : (diagR d).traceNorm = ∑ i, |d i| := by
  let B := diagR (fun i => |d i|)
  have hp : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (abs_nonneg _))
  have e : (diagR d)ᴴ * diagR d = B^2 := by
    unfold B diagR
    rw [pow_two,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← pow_two,← Complex.ofReal_pow,sq_abs]
  rw [Matrix.traceNorm,e,CFC.sqrt_sq B hp]
  change (trace (diagonal (fun i => ((|d i|:ℝ):ℂ)))).re = _
  simp [trace_diagonal,Complex.re_sum]

lemma tnconj {J : Type*} [Fintype J] [h : DecidableEq J] (U : unitaryGroup J ℂ) (A : Matrix J J ℂ) :
    (U.val * A * U.valᴴ).traceNorm = A.traceNorm := by
  have q : h = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst h
  exact Matrix.traceNorm_unitary_conj (U:=U) (A:=A)

-- For a trace-one Hermitian A the magnitude z of its negative part
-- bounds every eigenvalue below by -z. Every positive repair K has trace
-- at least z. Both inequalities follow by working in an eigenbasis of A.
lemma spectral (A K : Matrix I I ℂ) (hk : K.PosSemidef)
    (ha : (A+K).PosSemidef) (ht : A.trace.re=1) :
    let z := (A.traceNorm-1)/2
    z ≤ K.trace.re ∧ (A+(z:ℂ) • (1:Matrix I I ℂ)).PosSemidef := by
  let z := (A.traceNorm-1)/2
  have herm : A.IsHermitian := by
    simpa using ha.isHermitian.sub hk.isHermitian
  let U := herm.eigenvectorUnitary
  let V : Matrix I I ℂ := U.val
  let d := herm.eigenvalues
  have u : Vᴴ * V=1 := U.property.1
  have v : V * Vᴴ=1 := U.property.2
  have eq : A = V * diagR d * Vᴴ := by
    have h := herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have tn : A.traceNorm = ∑ i, |d i| := by
    rw [eq]
    exact (tnconj U _).trans (dnorm d)
  have tr : ∑ i, d i = 1 := by
    rw [eq,trace_mul_cycle,u,one_mul] at ht
    simpa [diagR,trace_diagonal,Complex.re_sum] using ht
  have valz : z = ∑ i, (|d i|-d i)/2 := by
    rw [←Finset.sum_div,sum_sub_distrib,tr,←tn]
  constructor
  · let R := Vᴴ*K*V
    have rh : R.PosSemidef := hk.conjTranspose_mul_mul_same V
    have eh : (diagR d + R).PosSemidef := by
      have h := ha.conjTranspose_mul_mul_same V
      rw [Matrix.mul_add,Matrix.add_mul,eq,←Matrix.mul_assoc,←Matrix.mul_assoc,
        u,Matrix.one_mul,Matrix.mul_assoc,u,Matrix.mul_one] at h
      exact h
    have rt : R.trace=K.trace := by unfold R;rw [trace_mul_cycle,v,one_mul]
    change z ≤ _
    rw [valz,←rt,Matrix.trace,Complex.re_sum]
    apply sum_le_sum
    intro i _
    have f := (Complex.nonneg_iff.mp (rh.diag_nonneg (i:=i))).1
    have g := (Complex.nonneg_iff.mp (eh.diag_nonneg (i:=i))).1
    simp only [Matrix.add_apply,diagR,diagonal_apply_eq,Complex.add_re,Complex.ofReal_re] at g
    change (|d i|-d i)/2 ≤ (R i i).re
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),sub_le_iff_le_add]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have lo (i : I) : (|d i|-d i)/2 ≤ z := by
      rw [valz]
      exact single_le_sum (f:=fun j => (|d j|-d j)/2)
        (fun j _ => div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)) (mem_univ i)
    have pos : (diagR d + (z:ℂ) • (1:Matrix I I ℂ)).PosSemidef := by
      have e : diagR d + (z:ℂ) • (1:Matrix I I ℂ) = diagR (fun i => d i+z) := by
        ext i j
        by_cases h : i=j <;> simp [diagR,h]
      rw [e]
      refine posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr ?_)
      linarith [lo i,neg_le_abs (d i)]
    have h := pos.mul_mul_conjTranspose_same V
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      v,←eq] at h
    exact h
end
end FlowerCut

open Finset Matrix
namespace FlowerCut
noncomputable section
set_option maxHeartbeats 1700000
abbrev Bit := Fin 2 × Fin 2
abbrev Rest (m : ℕ) := Fin m → Bit
abbrev Full (m : ℕ) := Fin 2 × Rest m
variable {m : ℕ}

def sign (v : Bit) : ℝ := if v.1=1 ∧ v.2=1 then -1 else 1
def phase (F : Finset (Fin m)) (x : Rest m) := ∏ i ∈ F, sign (x i)
def wt (p : ℝ) (F : Finset (Fin m)) := p^F.card * (1-p)^(m-F.card)
def avg (p : ℝ) (x : Rest m) := ∑ F ∈ (univ : Finset (Fin m)).powerset, wt p F * phase F x
def corr (p : ℝ) (x y : Rest m) :=
  ∑ F ∈ (univ : Finset (Fin m)).powerset, wt p F * (phase F x * phase F y)
def dim (m : ℕ) : ℝ := 4^m

lemma dim_pos (m : ℕ) : 0 < dim m := by unfold dim;positivity
lemma rest_sum (m : ℕ) : (∑ _x : Rest m, (1:ℝ)) = dim m := by
  simp [dim,Rest,Bit]

lemma gen (p : ℝ) (f : Fin m → ℝ) :
    (∑ F ∈ (univ : Finset (Fin m)).powerset, wt p F * ∏ i ∈ F, f i) =
    ∏ i, (p*f i+(1-p)) := by
  rw [Finset.prod_add]
  refine sum_congr rfl ?_
  intro F _
  rw [prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,wt]
  ring

lemma mass (m : ℕ) (p : ℝ) :
    (∑ F ∈ (univ : Finset (Fin m)).powerset, wt p F) = 1 := by
  simpa using gen p (fun _ : Fin m => 1)

lemma avg_prod (p : ℝ) (x : Rest m) : avg p x = ∏ i, (p*sign (x i)+(1-p)) :=
  gen p (fun i => sign (x i))
lemma corr_prod (p : ℝ) (x y : Rest m) :
    corr p x y = ∏ i, (p*(sign (x i)*sign (y i))+(1-p)) := by
  simpa only [corr,phase,prod_mul_distrib] using gen p (fun i => sign (x i)*sign (y i))

lemma diag_corr (p : ℝ) (x : Rest m) : corr p x x=1 := by
  rw [corr_prod]
  apply prod_eq_one
  intro i _
  unfold sign
  split <;> ring

lemma total_avg (m : ℕ) (p : ℝ) : ∑ x : Rest m, avg p x = dim m*(1-p/2)^m := by
  simp only [avg_prod]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin m => Bit) (fun _ b => p*sign b+(1-p))]
  have e : ∑ b : Bit, (p*sign b+(1-p)) = 4*(1-p/2) := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two,sign];ring
  simp [e,dim,mul_pow]

lemma norm_avg (m : ℕ) (p : ℝ) :
    (∑ x : Rest m, avg p x * avg p x) = dim m * (1-p+p^2)^m := by
  simp only [avg_prod,← prod_mul_distrib]
  let f (b : Bit) := (p*sign b+(1-p))*(p*sign b+(1-p))
  rw [← Fintype.prod_sum (κ:=fun _ : Fin m => Bit) (fun _ b => f b)]
  have e : ∑ b : Bit, f b = 4*(1-p+p^2) := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two,sign,f];ring
  simp [e,dim,mul_pow]

lemma total_corr (m : ℕ) (p : ℝ) :
    (∑ x : Rest m, ∑ y : Rest m, corr p x y) = (dim m)^2*(1-3*p/4)^m := by
  let f (a b : Bit) := p*(sign a*sign b)+(1-p)
  have e : ∑ a : Bit, ∑ b : Bit, f a b = 4^2*(1-3*p/4) := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
    simp [f,sign];ring
  have g (x : Rest m) : (∑ y : Rest m, corr p x y) = ∏ i, ∑ b : Bit, f (x i) b := by
    simp only [corr_prod]
    exact (Fintype.prod_sum (κ:=fun _ : Fin m => Bit) (fun i b => f (x i) b)).symm
  simp only [g]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin m => Bit) (fun _ a => ∑ b, f a b)]
  simp only [e,prod_const,card_univ,Fintype.card_fin,mul_pow,dim]
  rw [←pow_mul,←pow_mul,Nat.mul_comm 2 m]
end
end FlowerCut

open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace FlowerCut
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {m : ℕ}

-- The two cross blocks are rank one. Taking the central transpose puts
-- the average phase in the row coordinate of the upper right block.
def entry (p : ℝ) (x y : Full m) : ℝ :=
  if x.1=0 then (if y.1=0 then 1 else avg p x.2)
  else (if y.1=0 then avg p y.2 else corr p x.2 y.2)

def block (m : ℕ) (p : ℝ) : Matrix (Full m) (Full m) ℂ :=
  Matrix.of fun x y => ((1/(2*dim m)*entry p x y : ℝ) : ℂ)

def vec (p a : ℝ) (x : Full m) : ℝ := if x.1=0 then avg p x.2 else a

def outer {I : Type*} (w : I → ℝ) : Matrix I I ℂ :=
  vecMulVec (fun i => (w i:ℂ)) (star fun i => (w i:ℂ))
lemma op {I : Type*} [Fintype I] (w : I → ℝ) : (outer w).PosSemidef :=
  posSemidef_vecMulVec_self_star _
lemma oa {I : Type*} (w : I → ℝ) (x y : I) :
    outer w x y = ((w x*w y:ℝ) : ℂ) := by
  simp [outer,vecMulVec]

-- Completing the square replaces the two cross blocks by a positive
-- outer product of (avg,+a). The required correction uses (avg,-a).
def repair (m : ℕ) (p a : ℝ) : Matrix (Full m) (Full m) ℂ :=
  ((1/(4*a*dim m):ℝ):ℂ) • outer (vec p (-a))

lemma repair_pos (m : ℕ) (p a : ℝ) (ha : 0<a) : (repair m p a).PosSemidef := by
  unfold repair
  exact (op _).smul (Complex.zero_le_real.mpr (by have := dim_pos m;positivity))

def bottom (m : ℕ) (p : ℝ) : Matrix (Full m) (Full m) ℂ :=
  ∑ F ∈ (univ : Finset (Fin m)).powerset,
    (wt p F : ℂ) • outer (fun x => if x.1=0 then 0 else phase F x.2)
lemma bottom_pos (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (bottom m p).PosSemidef := by
  apply posSemidef_sum
  intro F _
  have h : 0 ≤ wt p F := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr h1) _)
  exact (op _).smul (Complex.zero_le_real.mpr h)
lemma bottom_apply (m : ℕ) (p : ℝ) (x y : Full m) :
    bottom m p x y =
      ((if x.1=0 then 0 else if y.1=0 then 0 else corr p x.2 y.2 : ℝ):ℂ) := by
  by_cases hx : x.1=0 <;> by_cases hy : y.1=0 <;>
    simp [bottom,Matrix.sum_apply,oa,hx,hy,corr,Complex.ofReal_sum]

lemma repaired (m : ℕ) (p a : ℝ) (ha : 0<a) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (block m p + repair m p a).PosSemidef := by
  let t (x : Full m) := if x.1=0 then (1:ℝ) else 0
  have hm := dim_pos m
  have e : block m p + repair m p a =
      ((1/(2*dim m):ℝ):ℂ) • (outer t + bottom m p) +
      ((1/(4*a*dim m):ℝ):ℂ) • outer (vec p a) := by
    ext x y
    simp only [Matrix.add_apply,block,of_apply,repair,Matrix.smul_apply,smul_eq_mul,oa,bottom_apply]
    by_cases hx : x.1=0 <;> by_cases hy : y.1=0 <;>
      simp [entry,vec,t,hx,hy] <;> field_simp <;> ring
  rw [e]
  exact (((op t).add (bottom_pos m p hp h1)).smul
    (Complex.zero_le_real.mpr (by positivity))).add
      ((op _).smul (Complex.zero_le_real.mpr (by positivity)))

lemma tr (m : ℕ) (p : ℝ) : (block m p).trace.re=1 := by
  have e (x : Full m) : entry p x x=1 := by unfold entry;split <;> simp_all [diag_corr]
  simp only [Matrix.trace,diag_apply,block,of_apply,e,Complex.re_sum,Complex.ofReal_re,mul_one]
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  have s : (∑ _x : Rest m, 1/(2*dim m))= dim m * (1/(2*dim m)) := by
    rw [← rest_sum m]
    simp
  rw [s]
  have := dim_pos m
  field_simp
  ring

lemma norm_vec (m : ℕ) (p a : ℝ) (e : a^2=(1-p+p^2)^m) :
    (∑ x : Full m, vec p (-a) x * vec p (-a) x) = 2*dim m*a^2 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  have s : (∑ _x : Rest m, (-a)*(-a)) = dim m * ((-a)*(-a)) := by
    rw [←rest_sum m,sum_mul];simp only [one_mul]
  simp only [vec,if_true,show (1:Fin 2) ≠ 0 by decide,if_false]
  rw [s,norm_avg,←e]
  ring

lemma tr_repair (m : ℕ) (p a : ℝ) (ha : 0<a) (e : a^2=(1-p+p^2)^m) :
    (repair m p a).trace.re = a/2 := by
  rw [repair,Matrix.trace_smul]
  simp only [smul_eq_mul,Matrix.trace,diag_apply,oa,←Complex.ofReal_sum,←Complex.ofReal_mul,
    Complex.ofReal_re,norm_vec m p a e]
  have := dim_pos m
  field_simp
  ring
end
end FlowerCut

open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace FlowerCut
noncomputable section
set_option maxHeartbeats 2600000
variable {m : ℕ}

lemma test_psd {I : Type*} [Fintype I] [DecidableEq I] (f : I → I → ℝ) (t z : ℝ)
    (h : (Matrix.of (fun i j => ((t*f i j:ℝ):ℂ)) + (z:ℂ) • (1:Matrix I I ℂ)).PosSemidef)
    (w : I → ℝ) :
    0 ≤ t*(∑ i, ∑ j, w i*f i j*w j)+z*(∑ i, w i*w i) := by
  have e := h.dotProduct_mulVec_nonneg (fun i => (w i:ℂ))
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add] at e
  apply Complex.zero_le_real.mp
  convert e using 1
  push_cast
  simp only [dotProduct,Matrix.mulVec,of_apply,Pi.star_apply,
    Pi.smul_apply,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  exact sum_congr rfl fun i _ => by ring

lemma quad (m : ℕ) (p a : ℝ) (e : a^2=(1-p+p^2)^m) :
    (∑ x : Full m, ∑ y : Full m, vec p (-a) x * entry p x y * vec p (-a) y) =
    (dim m * (1-p/2)^m)^2 - 2*a*dim m*(dim m*a^2) +
      a^2*(dim m^2*(1-3*p/4)^m) := by
  have s (z : ℝ) : (∑ _x : Rest m, z) = dim m * z := by
    rw [←rest_sum m,sum_mul];simp
  have u : (∑ x : Rest m, ∑ y : Rest m, avg p x * avg p y) = (dim m*(1-p/2)^m)^2 := by
    rw [←total_avg m p, pow_two,sum_mul]
    simp only [mul_sum]
  have v : (∑ x : Rest m, ∑ _y : Rest m, avg p x * avg p x * -a) =
      dim m * (dim m*a^2 * -a) := by
    simp only [s,←mul_sum,←sum_mul,norm_avg,←e]
  have b : (∑ _x : Rest m, ∑ y : Rest m, -a * avg p y * avg p y) =
      dim m * (-a*(dim m*a^2)) := by
    rw [s]
    simp only [mul_assoc,←mul_sum,norm_avg,←e]
  have c : (∑ x : Rest m, ∑ y : Rest m, -a * corr p x y * -a) =
      -a * (dim m^2*(1-3*p/4)^m) * -a := by
    simp only [←sum_mul,←mul_sum,total_corr]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,vec,entry,if_true,
    show (1:Fin 2) ≠ 0 by decide,if_false,mul_one,sum_add_distrib]
  rw [u,v,b,c]
  ring

end
end FlowerCut

open Matrix Finset
namespace FlowerCut
noncomputable section
set_option maxHeartbeats 2800000
variable {m : ℕ}
def coeff (F : Finset (Fin m)) (x : Full m) : ℂ :=
  ∏ i ∈ F, if x.1 = 1 ∧ (x.2 i).1 = 1 ∧ (x.2 i).2 = 1 then (-1 : ℂ) else 1
lemma c_eq (F : Finset (Fin m)) (b : Fin 2) (x : Rest m) :
    coeff F (b,x) = ((if b=0 then 1 else phase F x : ℝ):ℂ) := by
  fin_cases b <;> simp [coeff,phase,sign,Complex.ofReal_prod,apply_ite Complex.ofReal]

def rho (m : ℕ) (p : ℝ) : Matrix (Full m) (Full m) ℂ :=
  ∑ F ∈ (univ : Finset (Fin m)).powerset,
    (wt p F : ℂ) • Matrix.of fun x y =>
      (1:ℂ)/(2:ℂ)^(2*m+1)*coeff F x*coeff F y

lemma core (p : ℝ) (x y : Full m) :
    (∑ F ∈ (univ : Finset (Fin m)).powerset,
      wt p F*((if y.1=0 then 1 else phase F x.2)*(if x.1=0 then 1 else phase F y.2))) =
      entry p x y := by
  by_cases a : x.1=0 <;> by_cases b : y.1=0 <;>
    simp [entry,a,b,avg,corr]
  simpa using mass m p

lemma identity (m : ℕ) (p : ℝ) :
    ccz_flower_randomized_negativity m p = ((block m p).traceNorm-1)/2 := by
  change bipartite_negativity (rho m p) = _
  have e : (Matrix.of fun x y : Full m => rho m p (y.1,x.2) (x.1,y.2))=block m p := by
    ext x y
    have c : (2:ℂ)^(2*m+1) = 2 * (dim m:ℂ) := by
      unfold dim
      rw [pow_succ,pow_mul]
      push_cast
      norm_num
      ring
    simp only [of_apply,rho,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,block,c_eq,
      ←core p x y,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_one,Complex.ofReal_ofNat,mul_sum,c]
    exact sum_congr rfl fun F _ => by ring
  rw [bipartite_negativity,e]

end
end FlowerCut

open FlowerCut

theorem ccz_flower_negativity_sandwich (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    Real.sqrt ((1-p+p^2)^m) / 2 - ((1-p/2)^m)^2 / (4*(1-p+p^2)^m) - (1-3*p/4)^m / 4 ≤
      ccz_flower_randomized_negativity m p ∧
    ccz_flower_randomized_negativity m p ≤ Real.sqrt ((1-p+p^2)^m) / 2 := by
  let a := Real.sqrt ((1-p+p^2)^m)
  have h : 0 < (1-p+p^2)^m := pow_pos (by nlinarith [sq_nonneg (p-1/2)]) _
  have ha : 0<a := Real.sqrt_pos.mpr h
  have e : a^2=(1-p+p^2)^m := Real.sq_sqrt h.le
  have hn := dim_pos m
  have z := spectral _ _ (repair_pos m p a ha) (repaired m p a ha hp h1) (tr m p)
  rw [identity]
  refine ⟨?_,z.1.trans_eq (tr_repair m p a ha e)⟩
  have r := test_psd (fun x y : Full m => entry p x y) (1/(2*dim m)) _ z.2 (vec p (-a))
  rw [quad m p a e,norm_vec m p a e] at r
  change a / 2 - ((1-p/2)^m)^2 / (4*(1-p+p^2)^m) - (1-3*p/4)^m / 4 ≤ _
  rw [←e]
  have calcq (t b c : ℝ) :
      2 * dim m * a^2*t - 2 * dim m * a^2*(a/2-b^2/(4*a^2)-c/4) =
        1/(2*dim m)*((dim m*b)^2 - 2*a*dim m*(dim m*a^2) + a^2*(dim m^2*c))
          + t*(2*dim m*a^2) := by
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 2 * dim m * a^2 by positivity)
  rw [←sub_nonneg,calcq]
  exact r
