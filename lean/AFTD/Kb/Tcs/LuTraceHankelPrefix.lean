import AFTD.Prelude
import AFTD.Kb.Tcs.LuTraceDegreeFilter
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.C

/-!
# lu_trace_hankel_prefix

Topic: graphs   Node: 02a2c34e6bb1

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Moment formula for the prefix tests at a prime denominator, including the value chosen at zero. Compare the classical Hankel and continued fraction relation in https://arxiv.org/abs/1406.1593.

Let E/F be finite fields with x nonzero of full degree m and w dual to the top power of x as in LUMoment.Dual. Put e=n mod 2, c=1−e, and take z=0 for odd n. For r+1≤m+c, the two LUFlag.passes tests at X^c and 1 are equivalent to nonsingularity of the ordinary Hankel matrices of orders through ceil(r/2) and the shifted ones through floor(r/2) of A_i=Tr(w x^i (y−z)/x^c).
-/

namespace LUMoment
open Polynomial Finset Classical LUCount LUPoly LUCurve LUExact LUFlag LUMark
noncomputable section

variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x y w u : E} {z K : F} {m a b c r n : ℕ} {f g : F[X]}

def moment (F : Type) [Field F] [Algebra F E] (x w u : E) (i : ℕ) : F :=
  Algebra.trace F E (w*x^i*u)

def hankel (A : ℕ → F) (s b : ℕ) : Matrix (Fin b) (Fin b) F :=
  fun i l => A ((i:ℕ)+l+s)

def regular (A : ℕ → F) (r : ℕ) :=
  (∀ b ≤ (r+1)/2, (hankel A 0 b).det≠0) ∧ (∀ b ≤ r/2, (hankel A 1 b).det≠0)

lemma kernel (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    (h : Dual F m x w) (hb : b≤ m) (u : E) (s : ℕ) (t : Fin b → F) :
    (hankel (moment F x w u) s b).mulVec t=0 ↔
      ∃ P : F[X], Low P (m-b) ∧ aeval x P=x^s*u*aeval x (code t) := by
  rw [span he hd h hb]
  have row (i : Fin b) : (hankel (moment F x w u) s b).mulVec t i =
      Algebra.trace F E (w*x^(i:ℕ)*(x^s*u*aeval x (code t))) := by
    rw [←mul_assoc,read]
    rw [Matrix.mulVec,dotProduct]
    apply sum_congr rfl
    intro l _
    simp only [hankel,moment,pow_add]
    congr 2
    ring
  constructor
  · intro d i hi
    exact (row ⟨i,hi⟩).symm.trans (congrFun d ⟨i,hi⟩)
  · intro d
    exact funext fun i => (row i).trans (d i i.isLt)

lemma adjusted (ha : a+b=m+c) (hb : b≤ m) (hab : b≤ a) (hg : Low g b)
    (hx : x≠0) (hu : y-algebraMap F E z=x^c*u) :
    (∃ f : F[X], Low f a ∧ X^c ∣ f-C z*g ∧ aeval x f=y*aeval x g) ↔
      ∃ P : F[X], Low P (m-b) ∧ aeval x P=u*aeval x g := by
  have l : Low (C z*g) a := fun i hi => by rw [coeff_C_mul,hg _ (by omega),mul_zero]
  constructor
  · rintro ⟨f,hf,⟨P,hP⟩,ev⟩
    refine ⟨P,?_,?_⟩
    · intro i hi
      rw [← coeff_X_pow_mul P c i,←hP]
      exact LUHeads.sub_low hf l _ (by omega)
    · have t := congrArg (aeval x) hP
      rw [map_sub,map_mul,map_mul,map_pow,aeval_X,aeval_C,ev,←sub_mul,hu,mul_assoc] at t
      exact (mul_left_cancel₀ (pow_ne_zero _ hx) t).symm
  · rintro ⟨P,hP,e⟩
    refine ⟨X^c*P+C z*g,LUHeads.add_low ?_ l,⟨P,by rw [add_sub_cancel_right]⟩,?_⟩
    · intro i hi
      rw [coeff_X_pow_mul',if_pos (by omega)]
      exact hP _ (by omega)
    · rw [map_add,map_mul,map_mul,map_pow,aeval_X,aeval_C,e,←mul_assoc,←hu,sub_mul,sub_add_cancel]

lemma pass (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m) (hx : x≠0)
    (h : Dual F m x w) (hr : 2*r≤ m+c) (hr' : r≤ m)
    (s : ℕ) (hu : y-algebraMap F E z=x^c*(x^s*u)) :
    passes m r (X^c) (C z) x y ↔
      ∀ b ≤ r, (hankel (moment F x w u) s b).det≠0 := by
  unfold passes
  rw [natDegree_X_pow]
  constructor
  · intro d b hb H
    obtain ⟨t,ht,ht'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr H
    have k := (kernel he hd h (by omega) u s t).mp ht'
    obtain ⟨f,hf,dv,ev⟩ := (adjusted (a:=m+c-b) (by omega) (by omega) (by omega)
        (low_code t) hx hu).mpr k
    have e := (d.2 _ b (by omega) hb f _ hf (low_code t) dv ev).2
    exact ht (funext (code_zero e))
  · intro d
    refine ⟨by omega,?_⟩
    intro a b ha hb f g hf hg dv ev
    have t := (adjusted (a:=a) (m:=m) (by omega) (by omega) (by omega) hg hx hu).mp ⟨f,hf,dv,ev⟩
    let v : Fin b → F := fun i => g.coeff i
    have eg : code v=g := code_inv hg
    have k := (kernel he hd h (by omega) u s v).mpr (by rw [eg];exact t)
    have v0 : v=0 := Matrix.mulVec_injective_of_det_ne_zero (d b hb) (k.trans (Matrix.mulVec_zero _).symm)
    have gz : g=0 := by rw [←eg,v0];simp [code]
    rw [gz] at dv ev ⊢
    rw [mul_zero,sub_zero] at dv
    rw [map_zero,mul_zero] at ev
    obtain ⟨P,rfl⟩ := dv
    rw [map_mul,map_pow,aeval_X] at ev
    have zv := (mul_eq_zero.mp ev).resolve_left (pow_ne_zero c hx)
    have small : Low P m := by
      intro i hi
      rw [←coeff_X_pow_mul P c i]
      exact hf _ (by omega)
    have nz := (minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)).ne_zero
    have zP := LUHeads.from_low small ((degree_eq_natDegree nz).trans (by rw [hd]))
      (minpoly.dvd F x zv)
    simp [zP]

def sample (n : ℕ) (x y : E) (z : F) := (y-algebraMap F E z)/x^LUCount.c n

end
end LUMoment

open Polynomial LUCount LUPoly LUMark LUFlag LUMoment in
theorem lu_trace_hankel_prefix {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {x w y : E} {n m r : ℕ} {z : F}
    (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m) (hx : x≠0)
    (h : Dual F m x w) (hr : r+1≤ m+LUCount.c n) (hz : n%2=1 → z=0) :
    passes m ((r+1)/2) (X^LUCount.c n) (C z) x y ∧
    passes m (r/2) 1 (X^(n%2)*C z) x (x^(n%2)*y) ↔
      regular (moment F x w (sample n x y z)) r := by
  let u := sample n x y z
  have c1 : LUCount.c n=1-n%2 := rfl
  have v : y-algebraMap F E z=x^LUCount.c n * u :=
    (mul_div_cancel₀ _ (pow_ne_zero _ hx)).symm
  have eq : X^(n%2)*C z=C z := by
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e
    · rw [e,pow_zero,one_mul]
    · simp [hz e]
  have e2 : x^(n%2)*y-algebraMap F E z=x^0*(x^1*u) := by
    rw [pow_zero,one_mul,pow_one]
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e
    · rw [e,pow_zero,one_mul]
      simpa [c1,e] using v
    · have t : y=u := by simpa [c1,e,hz e] using v
      simp [e,t,hz e]
  have t := pass he hd hx h (r:=r/2) (c:=0) (by omega) (by omega) 1 e2
  rw [pow_zero] at t
  rw [eq,t,pass he hd hx h (by omega) (by omega) 0
    (show y-algebraMap F E z=x^LUCount.c n*(x^0*u) by simpa using v)]
  rfl
