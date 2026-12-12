import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_large_field_word

Topic: graphs   Node: ce3d7c25ee36

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For n ≥ 3 over an odd finite field F of size at least 8n², there is a word w of n nonzero increments in F and a nonzero d in F such that the top left transfer entry plus d times the bottom right transfer entry is divisible by X^n.
-/

namespace LUCurve
open Polynomial
variable {F : Type} [Field F] {s : Finset F} {y : F → F} {m n i j : ℕ}

lemma Test.top {f g : F[X]} (h : Test s y (i+1) (j+1) f g)
    (hf : Free s y m) (hm : i+j+1=m) (hg : g.coeff j ≠ 0) : f.coeff i ≠ 0 := by
  intro he
  have h0 := hf i (j+1) (by omega) f g (h.1.drop he) h.2.1 h.2.2
  exact hg (by rw [h0.2,coeff_zero])

lemma Test.subtop {f g : F[X]} (h : Test s y (i+2) j f g)
    (hf : Free s y m) (hm : i+1+j=m) (hs : Sym s y n) (h2 : (2:F) ≠ 0) :
    f.coeff i = 0 := by
  have H := (h.flip hs).mix h 1 ((-1:F)^(i+1))
  have hl := H.1.drop (by rw [coeff_sub,coeff_C_mul,coeff_C_mul,neg_coeff]; ring)
  have he := (hf _ _ hm _ _ hl H.2.1 H.2.2).1
  have he' := congrArg (fun p : F[X] => p.coeff i) he
  simp only [coeff_sub,coeff_C_mul,neg_coeff,coeff_zero,pow_succ] at he'
  apply (mul_eq_zero.mp (_ : 2*(-1:F)^i*f.coeff i = 0)).resolve_left
    (mul_ne_zero h2 (pow_ne_zero _ (by simp)))
  linear_combination he'

lemma lower_step {f p : F[X]} (hf : Low f (i+2)) (hp : Low p (i+1))
    (a : F) (ht : f.coeff (i+1) = a*p.coeff i)
    (he : f.coeff i = 0) (he' : ∀ b, i=b+1 → p.coeff b = 0) :
    Low (f-C a*(p*X)) i := by
  intro k hk
  rw [coeff_sub,coeff_C_mul]
  rcases hk.eq_or_lt with rfl | h
  · rw [he]
    cases i with
    | zero => simp
    | succ b => simp [coeff_mul_X,he' b rfl]
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [coeff_mul_X]
    by_cases e : b=i
    · rw [e,ht,sub_self]
    · rw [hf _ (by omega),hp _ (by omega),mul_zero,sub_self]

theorem divide (h2 : (2:F) ≠ 0) (hs : Sym s y n) (hf : Free s y m)
    (i j : ℕ) (hm : i+1+j=m) (f g p q : F[X])
    (h : Test s y (i+2) j f g) (h' : Test s y (i+1) (j+1) p q)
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
      have hnew : Test s y (i+1) (j+1+1) r t := by
        refine ⟨e,?_,?_⟩
        · rintro (_|k) hk
          · omega
          unfold t
          rw [coeff_sub,coeff_C_mul,coeff_mul_X,h.2.1 _ (by omega),
            h'.2.1 _ (by omega),mul_zero,sub_self]
        · intro x hx
          simp [r,t,h.2.2 x hx,h'.2.2 x hx]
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
end LUCurve

namespace LUCurve
open Polynomial
variable {F : Type} [Field F] {s : Finset F} {y : F → F} {n : ℕ}

theorem construct (h2 : (2:F) ≠ 0) (hs : Sym s y (n+1)) (hf : Free s y n)
    (hc : s.card = n) (hn : 2 ≤ n) :
    ∃ (w : List F) (z : F), w.length = n+1 ∧ (∀ a ∈ w, a ≠ 0) ∧ z ≠ 0 ∧
      Low (X^(n+1) - C z * lu_transfer w 0 0) n ∧ Low (lu_transfer w 1 1) n ∧
      ∀ x ∈ s, z * (lu_transfer w 0 0).eval x = y x ∧ (lu_transfer w 1 0).eval x = 0 := by
  classical
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
  let f := Lagrange.nodal s id
  let p := Lagrange.interpolate s id y
  have hid : Set.InjOn (id : F → F) s := Function.injective_id.injOn
  have hd : f.natDegree = i+1 := by simp [f,hc]
  have ht : f.coeff (i+1) = 1 := by
    rw [← hd]
    exact (Lagrange.nodal_monic : f.Monic)
  have ef (x : F) (hx : x ∈ s) : f.eval x = 0 := Lagrange.eval_nodal_at_node (v:=id) hx
  have ep (x : F) (hx : x ∈ s) : p.eval x = y x :=
    Lagrange.eval_interpolate_at_node y hid hx
  have hl : Low p (i+1) := by
    intro j hj
    apply coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le (Lagrange.degree_interpolate_lt y hid)
      (by exact_mod_cast (show s.card ≤ j by omega))
  have h : Test s y (i+2) 0 f 0 :=
    ⟨low_of_deg (by omega), by intro _ _; simp, by intro x hx; simp [ef x hx]⟩
  have h' : Test s y (i+1) 1 p 1 :=
    ⟨hl, by intro j hj; simp [coeff_one,show j ≠ 0 by omega], by intro x hx; simp [ep x hx]⟩
  obtain ⟨u,z,hu,hw,hz,e0,e1⟩ := divide h2 hs hf i 0 rfl f 0 p 1 h h'
    (by rw [ht]; simp) (by simp)
  let w := u ++ [1]
  have ha : C z * lu_transfer w 0 0 = f*X+p := by
    unfold w
    rw [lu_transfer_append]
    simp [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination X*e0+e1
  have hb : C z * lu_transfer w 1 0 = f := by
    unfold w
    rw [lu_transfer_append]
    simpa [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two] using e0
  refine ⟨w,z,by simp [w,hu],by
    intro x hx
    rcases List.mem_append.mp hx with he|he
    · exact hw x he
    · exact (List.mem_singleton.mp he).symm ▸ one_ne_zero,hz,?_,?_,?_⟩
  · rw [ha]
    have hsub := h.subtop hf rfl hs h2
    rintro (_|j) hj
    · omega
    rw [coeff_sub,coeff_add,coeff_mul_X,hl _ hj,add_zero,coeff_X_pow]
    split
    · rw [show j=i+1 by omega,ht,sub_self]
    · by_cases he : j=i
      · rw [he,hsub,sub_self]
      · rw [h.1 j (by omega),sub_self]
  · intro j hj
    unfold w
    rw [lu_transfer_append]
    simpa [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two] using (LUWalk.top u).2.2.1 j (by omega)
  · intro x hx
    have e2 := congrArg (Polynomial.eval x) ha
    have e3 := congrArg (Polynomial.eval x) hb
    simp only [eval_mul,eval_C,eval_add,ef x hx,ep x hx,zero_mul,zero_add] at e2 e3
    exact ⟨e2,(mul_eq_zero.mp e3).resolve_left hz⟩

theorem trace_at {K z d : F} (w : List F) (hw : w.length = n+1)
    (x b : F) (hv : Curve (n+1) K x b) (hK : K ≠ 0)
    (h0 : z * (lu_transfer w 0 0).eval x = b) (h1 : (lu_transfer w 1 0).eval x = 0)
    (hd : d * ((-1:F)^(n+1) * z^2) = K) :
    x^(n+1) - z*(lu_transfer w 0 0).eval x - d*(z*(lu_transfer w 1 1).eval x) = 0 := by
  have e := congrArg (Polynomial.eval x) (lu_transfer_det w)
  simp only [Matrix.det_fin_two,eval_sub,eval_mul,h1,mul_zero,sub_zero,
    eval_pow,eval_neg,eval_one,hw] at e
  have hb : b ≠ 0 := by intro he; simp [Curve,he,hK] at hv
  apply mul_left_cancel₀ hb
  rw [mul_zero,h0]
  unfold Curve at hv
  rw [← h0] at hv ⊢
  linear_combination -hv - d*z^2*e - hd

end LUCurve

open Polynomial in
theorem lu_large_field_word (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) (hq : 8*n^2 ≤ Nat.card F) :
    ∃ (w : List F) (d : F), w.length = n ∧ (∀ a ∈ w, a ≠ 0) ∧ d ≠ 0 ∧
      X ^ n ∣ lu_transfer w 0 0 + C d * lu_transfer w 1 1 := by
  obtain ⟨K,hK,s,y,hc,hs,hf,hv⟩ := lu_interpolation_data F h2 n hn hq
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [Nat.add_sub_cancel] at hc hf
  obtain ⟨w,z,hl,hw,hz,hA,hD,he⟩ := LUCurve.construct h2 hs hf hc (by omega)
  let d := K / ((-1:F)^(m+1) * z^2)
  have hne : (-1:F)^(m+1)*z^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hz)
  refine ⟨w,d,hl,hw,div_ne_zero hK hne,?_⟩
  let R := X^(m+1) - C z * lu_transfer w 0 0 - C d * (C z * lu_transfer w 1 1)
  have hlow : LUCurve.Low R m := by
    intro j hj
    unfold R
    rw [coeff_sub,hA j hj,coeff_C_mul,coeff_C_mul,hD j hj]; ring
  have heval : LUCurve.Fits s y R 0 := by
    intro x hx
    simp only [R,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_zero,mul_zero]
    exact LUCurve.trace_at w hl x _ (hv x hx) hK (he x hx).1 (he x hx).2
      (div_mul_cancel₀ _ hne)
  have heq := (hf m 0 rfl R 0 hlow (by intro _ _; simp) heval).1
  unfold R at heq
  refine ⟨C (z⁻¹),?_⟩
  have hi : C (z⁻¹)*C z = (1:F[X]) := by rw [← map_mul,inv_mul_cancel₀ hz,map_one]
  linear_combination -C (z⁻¹)*heq - (lu_transfer w 0 0+C d*lu_transfer w 1 1)*hi
