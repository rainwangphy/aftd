import AFTD.Prelude
import AFTD.Kb.Tcs.LuNormWeightedQuadraticPhase
import AFTD.Kb.Tcs.LuLinearPairConflict
import AFTD.Kb.Tcs.LuCubicChoiceConflict

/-!
# lu_quadratic_trace_norm_incidence

Topic: graphs   Node: 3cf7098b136b

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Controls exceptional sets at the second paired test with degree-one cofactor. A separate estimate is needed for the choices lost earlier.

For finite fields E/F of orders Q and q in odd characteristic, let f be any F-valued function of the trace and norm over F. The number A of x in E with Tr(x²)=f(Tr(x),Norm(x)) satisfies (qA−Q)^4≤36 q^10 Q³.
-/

namespace LUPhase
open Finset Classical
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

def term (ψ : AddChar F ℂ) (f : F → F → F) (a t b : F) (x : E) : ℂ :=
  if a=0 then 0 else ψ (a * (Algebra.trace F E (x^2) - f t (Algebra.norm F x)) +
    b * (Algebra.trace F E x-t))

lemma char_sum (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (u : F) :
    ∑ a : F, (if a=0 then (0:ℂ) else ψ (a*u)) =
    (if u=0 then (Fintype.card F:ℂ) else 0)-1 := by
  have h (a : F) : (if a=0 then (0:ℂ) else ψ (a*u)) =
      ψ (a*u) - (if a=0 then 1 else 0) := by
    by_cases ha : a=0 <;> simp [ha]
  simp_rw [h]
  rw [sum_sub_distrib,AddChar.sum_mulShift _ hp]
  simp

lemma point (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (f : F → F → F) (x : E) :
    (∑ a : F, ∑ t : F, ∑ b : F, term ψ f a t b x) = (Fintype.card F:ℂ)*
      ((if Algebra.trace F E (x^2)=f (Algebra.trace F E x) (Algebra.norm F x) then
        (Fintype.card F:ℂ) else 0)-1) := by
  have k (a t : F) : (∑ b : F, term ψ f a t b x) =
      if Algebra.trace F E x=t then (Fintype.card F:ℂ)*
        (if a=0 then 0 else ψ (a*(Algebra.trace F E (x^2)-f t (Algebra.norm F x)))) else 0 := by
    by_cases ha : a=0
    · simp [term,ha]
    simp only [term,if_neg ha,AddChar.map_add_eq_mul,←Finset.mul_sum,AddChar.sum_mulShift _ hp,
      sub_eq_zero]
    split <;> simp [mul_comm]
  simp_rw [k]
  have e : Algebra.trace F E (x^2) = f (Algebra.trace F E x) (Algebra.norm F x) ↔ Algebra.trace F E (x^2) - f (Algebra.trace F E x) (Algebra.norm F x)=0 := sub_eq_zero.symm
  rw [e]
  simp only [Finset.sum_ite_eq,mem_univ,if_true,←Finset.mul_sum,char_sum ψ hp]

lemma all_sum (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (f : F → F → F) :
    (∑ a : F, ∑ t : F, ∑ b : F, ∑ x : E, term ψ f a t b x) =
      (Fintype.card F:ℂ)*((Fintype.card F:ℂ)*(univ.filter fun x : E =>
        Algebra.trace F E (x^2)=f (Algebra.trace F E x) (Algebra.norm F x)).card -
          Fintype.card E) := by
  have e := sum_congr (s₁:=univ) rfl fun x (_ : x∈(univ : Finset E)) => point ψ hp f x
  rw [←Finset.mul_sum,sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_univ,mul_one,mul_comm (_:ℂ) (Fintype.card F:ℂ)] at e
  rw [←e,sum_comm (f:=fun x a => ∑ t : F, ∑ b : F, term ψ f a t b x)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (f:=fun x t => ∑ b : F, term ψ f a t b x)]
  exact sum_congr rfl (fun t _ => sum_comm)

lemma mode (h2 : (2:F)≠0) (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (f : F → F → F)
    (a t b : F) :
    ‖∑ x : E, term ψ f a t b x‖ ≤
      Real.sqrt (6*(Fintype.card F:ℝ)*Fintype.card E*Real.sqrt (Fintype.card E)) := by
  by_cases ha : a=0
  · simp only [term,if_pos ha,sum_const_zero,norm_zero]
    exact Real.sqrt_nonneg _
  let χ := ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom
  have hc : χ≠1 := by
    have nh : ψ≠1 := by simpa using hp (one_ne_zero (α:=F))
    obtain ⟨z,hz⟩ := AddChar.ne_one_iff.mp nh
    obtain ⟨x,hx⟩ := Algebra.trace_surjective F E z
    exact AddChar.ne_one_iff.mpr ⟨x,by change ψ (Algebra.trace F E x)≠1; rwa [hx]⟩
  let W (N : F) := ψ (-(a*f t N+b*t))
  have hw (N : F) : ‖W N‖≤1 := by simp [W]
  have h (x : E) : term ψ f a t b x = W (Algebra.norm F x) *
      χ (algebraMap F E a*x^2+algebraMap F E b*x) := by
    rw [term,if_neg ha]
    change ψ _ = ψ (-(a*f t (Algebra.norm F x)+b*t)) *
      ψ (Algebra.trace F E (algebraMap F E a*x^2+algebraMap F E b*x))
    rw [←AddChar.map_add_eq_mul,map_add (Algebra.trace F E),←Algebra.smul_def,←Algebra.smul_def,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    congr 1
    ring
  have he : (2:E)≠0 := by
    rw [←map_ofNat (algebraMap F E) 2];simpa using (algebraMap F E).injective.ne h2
  have he' : algebraMap F E a≠0 := by simpa using (algebraMap F E).injective.ne ha
  rw [sum_congr rfl (fun x _ => h x)]
  exact Real.le_sqrt_of_sq_le (lu_norm_weighted_quadratic_phase he hc he' _ hw)

end
end LUPhase

open Finset Classical in
theorem lu_quadratic_trace_norm_incidence {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (h2 : (2:F)≠0) (f : F → F → F) :
    let A := (univ.filter fun x : E => Algebra.trace F E (x^2) =
      f (Algebra.trace F E x) (Algebra.norm F x)).card
    ((Fintype.card F:ℝ)*A-Fintype.card E)^4 ≤
      36*(Fintype.card F:ℝ)^10*(Fintype.card E:ℝ)^3 := by
  classical
  let p := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp : p.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let q := (Fintype.card F:ℝ)
  let Q := (Fintype.card E:ℝ)
  let R := Real.sqrt (6*q*Q*Real.sqrt Q)
  let A := (univ.filter fun x : E => Algebra.trace F E (x^2) =
    f (Algebra.trace F E x) (Algebra.norm F x)).card
  have u : ‖∑ a : F, ∑ t : F, ∑ b : F, ∑ x : E, LUPhase.term p f a t b x‖ ≤
      ∑ _a : F, ∑ _t : F, ∑ _b : F, R := by
    refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
    refine (norm_sum_le ..).trans (sum_le_sum fun t _ => ?_)
    exact (norm_sum_le ..).trans (sum_le_sum fun b _ => LUPhase.mode h2 p hp f a t b)
  rw [LUPhase.all_sum (E:=E) p hp f] at u
  simp only [sum_const,card_univ,
    nsmul_eq_mul] at u
  have t : q*|q*A-Q| ≤ q*(q*(q*R)) := by
    have e : ‖((q*(q*A-Q):ℝ):ℂ)‖ ≤ q*(q*(q*R)) := by
      simpa only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub,q,Q,A] using u
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold q;positivity : 0≤q)] at e
    exact e
  have p0 : 0<q := by unfold q;positivity
  have p1 : 0<Q := by unfold Q;positivity
  have h := le_of_mul_le_mul_left t p0
  have r := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [(show Even 4 from ⟨2,rfl⟩).pow_abs] at r
  refine r.trans (le_of_eq ?_)
  change (q*(q*R))^4=36*q^10*Q^3
  have r2 : R^2=6*q*Q*Real.sqrt Q := Real.sq_sqrt (by positivity)
  rw [show (q*(q*R))^4=q^8*(R^2)^2 by ring,r2,
      mul_pow,Real.sq_sqrt p1.le]
  ring
