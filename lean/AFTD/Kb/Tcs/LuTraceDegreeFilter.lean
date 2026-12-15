import AFTD.Prelude
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuExactSplitWindows

/-!
# lu_trace_degree_filter

Topic: graphs   Node: c286c7645cbb

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Trace-dual basis in the prime flag test. This linear algebra step is classical.

Let x have full degree m>0 in an extension E/F of finite fields of degree m. There exists w in E for which Tr(w f(x)) gives the last coefficient on polynomials f of degree below m. For any b≤m, u is represented by a polynomial of degree below m−b if and only if Tr(w x^i u)=0 for every i<b. Degree below zero means just the zero polynomial.
-/

namespace LUMoment
open Polynomial Finset Classical LUCount LUPoly LUCurve LUExact
noncomputable section

variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x y w u : E} {m b : ℕ} {f : F[X]}

def Dual (F : Type) [Field F] [Algebra F E] (m : ℕ) (x w : E) : Prop :=
  ∀ f : F[X], Low f m → Algebra.trace F E (w*aeval x f)=f.coeff (m-1)

lemma read (t : Fin b → F) (x w : E) :
    Algebra.trace F E (w*aeval x (code t)) =
      ∑ i : Fin b, Algebra.trace F E (w*x^(i:ℕ))*t i := by
  simp only [code,map_sum,map_mul,map_pow,aeval_C,aeval_X,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,mul_comm _ (algebraMap F E _),←Algebra.smul_def,
      map_smul,smul_eq_mul,mul_comm]

lemma rep (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m) (u : E) :
    ∃ f : F[X], Low f m ∧ aeval x f=u := by
  obtain ⟨f,hf,hu⟩ := realize_small F x (hd.trans he.symm) u
  have nz := (minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)).ne_zero
  rw [degree_eq_natDegree nz,hd] at hf
  exact ⟨_,(degree_lt_iff_coeff_zero ..).mp hf,hu⟩

lemma dual_exists (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m)
    (hm : 0< m) : ∃ w : E, Dual F m x w := by
  let Φ : E → (Fin m → F) := fun w i => Algebra.trace F E (w*x^(i:ℕ))
  have inj : Function.Injective Φ := by
    intro u v h
    by_contra ne
    obtain ⟨z,hz⟩ := Algebra.trace_surjective F E 1
    obtain ⟨f,hf,ev⟩ := rep he hd (z/(u-v))
    have eq : Algebra.trace F E (u*aeval x f)=Algebra.trace F E (v*aeval x f) := by
      have h' := congrArg (fun l : Fin m → F => ∑ i, l i*f.coeff i) h
      simpa only [←read,code_inv hf] using (show
        (∑ i : Fin m, Algebra.trace F E (u*x^(i:ℕ))*f.coeff i)=
        ∑ i : Fin m, Algebra.trace F E (v*x^(i:ℕ))*f.coeff i from h')
    rw [←sub_eq_zero,←map_sub,←sub_mul,ev,mul_div_cancel₀ _ (sub_ne_zero.mpr ne),hz] at eq
    exact one_ne_zero eq
  have card : Fintype.card E=Fintype.card (Fin m → F) := by
    rw [Fintype.card_fun,Fintype.card_fin,←he,←Nat.card_eq_fintype_card,
      ←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=F)]
  let j : Fin m := ⟨m-1,by omega⟩
  obtain ⟨w,hw⟩ := ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨inj,card⟩).2
    (fun i => if i=j then 1 else 0)
  refine ⟨w,fun f hf => ?_⟩
  have u := read (fun i : Fin m => f.coeff i) x w
  rw [code_inv hf] at u
  have h (i : Fin m) : Algebra.trace F E (w*x^(i:ℕ))=(if i=j then 1 else 0) := congrFun hw i
  rw [u]
  simp [h,ite_mul,j]

lemma shift (h : Dual F m x w) (hf : Low f (m-b)) (i : ℕ) (hi : i< b) (hb : b≤ m) :
    Algebra.trace F E (w*x^i*aeval x f)=0 := by
  have hp : Low (X^i*f) (m-1) := by
    intro j hj
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hf _ (by omega)
    · rfl
  have t := h _ (hp.mono (by omega))
  rw [map_mul (aeval x),map_pow,aeval_X,←mul_assoc] at t
  exact t.trans (hp _ le_rfl)

lemma span (he : Module.finrank F E=m) (hd : (minpoly F x).natDegree=m) (h : Dual F m x w)
    (hb : b≤ m) (u : E) :
    (∃ f : F[X], Low f (m-b) ∧ aeval x f=u) ↔
      ∀ i < b, Algebra.trace F E (w*x^i*u)=0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩ i hi
    exact shift h hf i hi hb
  · intro vanish
    obtain ⟨f,hf,hu⟩ := rep he hd u
    refine ⟨f,?_,hu⟩
    have recu (k : ℕ) (hk : k≤ b) : Low f (m-k) := by
      induction k with
      | zero => simpa using hf
      | succ k ih =>
        have prior := ih (by omega)
        have hl : Low (X^k*f) m := by
          intro j hj
          rw [coeff_X_pow_mul',if_pos (by omega)]
          exact prior _ (by omega)
        have t := h _ hl
        rw [map_mul (aeval x),map_pow,aeval_X,←mul_assoc,hu,vanish k hk,coeff_X_pow_mul',
          if_pos (by omega),show m-1-k=m-(k+1) by omega] at t
        apply Low.drop _ t.symm
        rwa [show m-(k+1)+1=m-k by omega]
    exact recu b le_rfl

end
end LUMoment

open Polynomial LUMoment in
theorem lu_trace_degree_filter {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} {x : E} (he : Module.finrank F E=m)
    (hd : (minpoly F x).natDegree=m) (hm : 0< m) :
    ∃ w : E, Dual F m x w ∧ ∀ b ≤ m, ∀ u : E,
      (∃ f : F[X], LUCurve.Low f (m-b) ∧ aeval x f=u) ↔
      ∀ i < b, Algebra.trace F E (w*x^i*u)=0 := by
  obtain ⟨w,h⟩ := dual_exists he hd hm
  exact ⟨w,h,fun _ hb u => LUMoment.span he hd h hb u⟩
