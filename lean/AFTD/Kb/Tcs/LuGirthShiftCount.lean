import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuLinearFraction
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuLargeFieldWord
import AFTD.Kb.Tcs.LuGirthFactorCriterion
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.SymB
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# lu_girth_shift_count

Topic: graphs   Node: dd0683222dd2

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a field with (2 : F) ≠ 0. Let k ≥ 2 and n satisfy k+4 = 2n or k+5 = 2n. Fix nonzero K in F. If the finite set of all LUShift.State n K has size greater than n times the number whose first polynomial has degree different from n−1, then the girth of lazebnik_ustimenko_lambda_graph F k is 2n.
-/

namespace LUShift
open Polynomial LUCurve
variable {F : Type} [Field F] {B Y : F[X]} {m n i j : ℕ}

def Rel (B Y : F[X]) (a b : ℕ) (f g : F[X]) : Prop :=
  Low f a ∧ Low g b ∧ B ∣ f-Y*g

lemma Rel.combine {a b : ℕ} {f g : F[X]} (h : Rel B Y a b f g)
    (hs : Sign (n+1) B ∧ Sign n Y) (j : ℕ) :
    Rel B Y a b (C 1 * f.comp (-X) - C ((-1:F)^j)*f)
      (C 1 * (C ((-1:F)^n) * g.comp (-X)) - C ((-1:F)^j)*g) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [coeff_sub,coeff_C_mul,neg_coeff,mul_zero,sub_self,h.1 i hi]
  · intro i hi
    simp only [coeff_sub,coeff_C_mul,neg_coeff,mul_zero,sub_self,h.2.1 i hi]
  · obtain ⟨p,he⟩ := h.2.2
    have hh := congrArg (fun z : F[X] => z.comp (-X)) he
    rw [sub_comp,mul_comp,hs.2,mul_comp,hs.1] at hh
    refine ⟨(-1:F[X])^(n+1) * p.comp (-X) - (-1:F[X])^j*p,?_⟩
    simp only [map_one,map_pow,map_neg]
    linear_combination hh-(-1:F[X])^j*he

lemma Rel.top {f g : F[X]} (h : Rel B Y (i+1) (j+1) f g)
    (hf : Free B Y m) (hm : i+j+1=m) (hg : g.coeff j ≠ 0) : f.coeff i ≠ 0 := by
  intro he
  have h0 := hf i (j+1) (by omega) f g (h.1.drop he) h.2.1 h.2.2
  exact hg (by rw [h0.2,coeff_zero])

lemma Rel.subtop {f g : F[X]} (h : Rel B Y (i+2) j f g)
    (hf : Free B Y m) (hm : i+1+j=m) (hs : Sign (n+1) B ∧ Sign n Y) (h2 : (2:F) ≠ 0) :
    f.coeff i = 0 := by
  have H := h.combine hs (i+1)
  have hl := H.1.drop (by rw [coeff_sub,coeff_C_mul,coeff_C_mul,neg_coeff]; ring)
  have he := (hf _ _ hm _ _ hl H.2.1 H.2.2).1
  have he' := congrArg (fun p : F[X] => p.coeff i) he
  simp only [coeff_sub,coeff_C_mul,neg_coeff,coeff_zero,pow_succ] at he'
  apply (mul_eq_zero.mp (_ : 2*(-1:F)^i*f.coeff i = 0)).resolve_left
    (mul_ne_zero h2 (pow_ne_zero _ (by simp)))
  linear_combination he'

theorem divide (h2 : (2:F) ≠ 0) (hs : Sign (n+1) B ∧ Sign n Y) (hf : Free B Y m)
    (i j : ℕ) (hm : i+1+j=m) (f g p q : F[X])
    (h : Rel B Y (i+2) j f g) (h' : Rel B Y (i+1) (j+1) p q)
    (h0 : f.coeff (i+1) ≠ 0) (hp : q.coeff j ≠ 0) :
    ∃ (w : List F) (z : F), w.length = i+1 ∧ (∀ a ∈ w, a ≠ 0) ∧ z ≠ 0 ∧
      C z * lu_transfer w 0 0 = f ∧ C z * lu_transfer w 1 0 = p := by
  induction i using Nat.strong_induction_on generalizing j f g p q with
  | h i ih =>
    have ht := h'.top hf (by omega) hp
    let a := f.coeff (i+1) / p.coeff i
    have ha : a ≠ 0 := div_ne_zero h0 ht
    have e := lower_step h.1 h'.1 a (div_mul_cancel₀ _ ht).symm
      (h.subtop hf hm hs h2) (by
        intro b hb
        subst i
        exact h'.subtop hf (by omega) hs h2)
    cases i with
    | zero =>
      have hp0 : C (p.coeff 0) = p := by
        ext k
        cases k with
        | zero => simp
        | succ k => rw [coeff_C,if_neg (by omega),h'.1 _ (by omega)]
      refine ⟨[a],p.coeff 0,rfl,by simp [ha],ht,?_,?_⟩
      · have he := sub_eq_zero.mp e.zero
        simp [lu_transfer,hp0]
        linear_combination -he
      · simp [lu_transfer,hp0]
    | succ i =>
      let r := f-C a*(p*X)
      let t := g-C a*(q*X)
      have ht' : t.coeff (j+1) ≠ 0 := by
        simp only [t,coeff_sub,coeff_C_mul,coeff_mul_X,h.2.1 _ (by omega : j ≤ j+1),zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero ha hp)
      have hnew : Rel B Y (i+1) (j+1+1) r t := by
        refine ⟨e,?_,?_⟩
        · rintro (_|k) hk
          · omega
          unfold t
          rw [coeff_sub,coeff_C_mul,coeff_mul_X,h.2.1 _ (by omega),
            h'.2.1 _ (by omega),mul_zero,sub_self]
        · have hd := dvd_sub h.2.2 (dvd_mul_of_dvd_right h'.2.2 (C a*X))
          convert hd using 1
          unfold r t
          ring
      obtain ⟨w,z,hl,hw,hz,hw0,hw1⟩ := ih i (by omega) (j+1) (by omega) p q r t h' hnew ht ht'
      refine ⟨w++[a],z,by simp [hl],by
        intro x hx
        rcases List.mem_append.mp hx with he|he
        · exact hw x he
        · exact (List.mem_singleton.mp he).symm ▸ ha,hz,?_,?_⟩
      · rw [lu_transfer_append]
        simp [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two]
        unfold r at hw1
        linear_combination C a * X * hw0 + hw1
      · rw [lu_transfer_append]
        simpa [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two] using hw0
end LUShift

namespace LUShift
open Polynomial LUCurve
variable {F : Type} [Field F] {K : F} {B P : F[X]}

lemma construct (h2 : (2:F) ≠ 0) (m : ℕ) (hd : B.natDegree = m+1)
    (h : State (m+2) K B P) (hf : Free B P (m+1)) :
    ∃ (w : List F) (z : F), w.length = m+2 ∧ (∀ a ∈ w, a ≠ 0) ∧ z ≠ 0 ∧
      C z * lu_transfer w 0 0 = X*B+P ∧ C z * lu_transfer w 1 0 = B ∧
      (X^(m+2)-(X*B+P)).degree < ↑(m+1) := by
  have hl := h.low
  rw [degree_eq_natDegree h.monic.ne_zero,hd] at hl
  have ht : B.coeff (m+1) = 1 := by rw [← hd]; exact h.monic
  have H : Rel B P (m+2) 0 B 0 := ⟨low_of_deg (by omega),by intro _ _; simp,by simp⟩
  have H' : Rel B P (m+1) 1 P 1 := ⟨(degree_lt_iff_coeff_zero _ _).mp hl,by
    intro i hi; simp [coeff_one,show i ≠ 0 by omega],by simp⟩
  have hs := And.intro h.symB h.symP
  obtain ⟨u,z,hu,h0,hz,hb,hp⟩ := divide h2 hs hf m 0 rfl B 0 P 1 H H'
    (by rw [ht];simp) (by simp)
  refine ⟨u++[1],z,by simp [hu],?_,hz,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with e|e
    · exact h0 x e
    · exact (List.mem_singleton.mp e).symm ▸ one_ne_zero
  · rw [(LUFrac.step ..).1,hb,hp,map_one,one_mul,mul_comm B]
  · rw [(LUFrac.step ..).2,hb]
  · apply (degree_lt_iff_coeff_zero _ _).mpr
    have hs' := H.subtop hf rfl hs h2
    rintro (_|i) hi
    · omega
    rw [coeff_sub,coeff_add,mul_comm X,coeff_mul_X,H'.1 _ hi,add_zero,coeff_X_pow]
    split
    · rw [show i=m+1 by omega,ht,sub_self]
    · by_cases he : i=m
      · rw [he,hs',sub_self]
      · rw [H.1 _ (by omega),sub_self]
end LUShift

open Polynomial in
theorem lu_girth_shift_count {F : Type} [Field F] (h2 : (2:F) ≠ 0) (k n : ℕ)
    (hk : 2 ≤ k) (hkn : k+4 = 2*n ∨ k+5 = 2*n) (K : F) (hK : K ≠ 0)
    (S : Finset (F[X] × F[X])) (hs : ∀ t, t ∈ S ↔ LUShift.State n K t.1 t.2)
    (hc : n * (S.filter (fun t => t.1.natDegree ≠ n-1)).card < S.card) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*n := by
  obtain ⟨B,P,h,hb,hf⟩ := lu_shift_free n K (by omega) hK S hs hc
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨w,z,hw,h0,hz,ha,he,hl⟩ := LUShift.construct h2 m hb h hf
  have hdiv : C z*lu_transfer w 1 0 ∣
      C z*lu_transfer w 0 0 * (X^(m+2) - C z*lu_transfer w 0 0)-C K := by
    rw [ha,he]
    obtain ⟨q,hq⟩ := h.divides
    refine ⟨q+X*(X^(m+2)-2*P-X*B),?_⟩
    unfold LUShift.N at hq
    linear_combination hq
  let d := K / ((-1:F)^w.length * z^2)
  have hu : (-1:F)^w.length * z^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hz)
  have hd : d ≠ 0 := div_ne_zero hK hu
  have hd' := LUFrac.product_eq w z d
  rw [div_mul_cancel₀ _ hu] at hd'
  have hn : w ≠ [] := by intro e; simp [e] at hw
  have ht := LUFrac.cancel_factor hK hd' hdiv (by
    rw [he,degree_eq_natDegree h.monic.ne_zero,hb]
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · rw [ha]; exact hl
    · rw [← hw];exact LUFrac.smallD w hn z d)
  rw [← hw] at hkn ht ⊢
  apply lu_trace_girth w d hd h0 _ k hk hkn
  refine ⟨C z⁻¹,?_⟩
  have hi : C z⁻¹*C z = (1:F[X]) := by rw [← map_mul,inv_mul_cancel₀ hz,map_one]
  linear_combination -C z⁻¹ * ht - (lu_transfer w 0 0 + C d * lu_transfer w 1 1)*hi
