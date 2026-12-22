import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op4040_radial_square_factorization

Topic: combinatorics   Node: c80dec20636c

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

For every real dimension parameter at least two and index j at most p, the square of the monic radial polynomial of index j factors as a product of j quadratics t²+c_i with nonnegative constants c_i.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace RadialRoots
open Polynomial Finset

lemma factors (P : ℂ[X]) (m : ℕ) (hm : P.Monic) (hn : P.natDegree=m)
    (hi : ∀ z : ℂ, P.eval z=0 → z.re=0) :
    ∃ r : Fin m → ℂ, (∀ i, (r i).re=0) ∧ ∀ z, P.eval z = ∏ i, (z-r i) := by
  classical
  have hs := IsAlgClosed.splits P
  let L := P.roots.toList
  have hl : L.length=m := by
    rw [show L=P.roots.toList from rfl,Multiset.length_toList,←hs.natDegree_eq_card_roots,hn]
  clear hn
  subst m
  refine ⟨fun i => L[i.val],fun i => hi _ ?_,fun z => ?_⟩
  · apply (Polynomial.mem_roots hm.ne_zero).mp
    have e := List.getElem_mem (l:=L) i.isLt
    have eq : (L : Multiset ℂ) = P.roots := Multiset.coe_toList _
    exact (congrArg (fun s : Multiset ℂ => L[i.val] ∈ s) eq).mp (Multiset.mem_coe.mpr e)
  · rw [hs.eval_eq_prod_roots_of_monic hm]
    have u := Fin.prod_univ_fun_getElem L (fun t => z-t)
    rw [u]
    change _ = ((L.map (fun t => z-t) : List ℂ) : Multiset ℂ).prod
    rw [←Multiset.map_coe,show (L : Multiset ℂ) = P.roots from Multiset.coe_toList _]

lemma logder (P : ℂ[X]) (m : ℕ) (r : Fin m → ℂ)
    (hr : ∀ z, P.eval z = ∏ i, (z-r i))
    (z : ℂ) (hz : ∀ i, z ≠ r i) :
    P.derivative.eval z = P.eval z * ∑ i, 1/(z-r i) := by
  have h (i : Fin m) : HasDerivAt (fun y => y-r i) 1 z :=
    (hasDerivAt_id' z).sub_const _
  have d : HasDerivAt (fun y => P.eval y) (∑ i, (∏ j ∈ univ.erase i, (z-r j)) • (1:ℂ)) z := by
    simp_rw [hr]
    exact HasDerivAt.fun_finsetProd (u:=univ) fun i _ => h i
  rw [(P.hasDerivAt z).unique d,hr,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [←mul_prod_erase _ _ hi,smul_eq_mul]
  have e := sub_ne_zero.mpr (hz i)
  field_simp

lemma part (z r : ℂ) (hr : r.re=0) (hne : z ≠ r) :
    ((z^2-1)*(1/(z-r))).re*z.re ≤ z.re^2 := by
  rw [show (z^2-1)*(1/(z-r))=z+r+(r*r-1)/(z-r) by
    have e := sub_ne_zero.mpr hne; field_simp;ring]
  rw [Complex.add_re,Complex.add_re,Complex.div_re,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im]
  simp only [hr,Complex.one_re,Complex.one_im,Complex.sub_re,zero_mul,mul_zero,sub_zero,
    add_zero]
  have a := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  field_simp
  nlinarith only [sq_nonneg z.re, sq_nonneg (r.im*z.re)]

lemma root_step (m : ℕ) (P : ℂ[X]) (hm : P.Monic) (hn : P.natDegree=m)
    (hi : ∀ z : ℂ, P.eval z=0 → z.re=0)
    (b : ℝ) (hb : (m:ℝ) < b) (z : ℂ)
    (hz : (b:ℂ)*z*P.eval z - (z^2-1)*P.derivative.eval z=0) : z.re=0 := by
  by_contra ne
  obtain ⟨r,h0,hr⟩ := factors P m hm hn hi
  have nz (i) : z ≠ r i := by intro e; exact ne (e ▸ h0 i)
  have hp : P.eval z ≠ 0 := fun e => ne (hi z e)
  rw [logder P m r hr z nz] at hz
  have he : (b:ℂ)*z=∑ i, (z^2-1)*(1/(z-r i)) := by
    apply mul_right_cancel₀ hp
    rw [←mul_sum]
    linear_combination hz
  have u := sum_le_sum (s:=univ) fun i _ => part z (r i) (h0 i) (nz i)
  rw [←sum_mul,←Complex.re_sum,←he,Complex.mul_re] at u
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  exact (mul_lt_mul_of_pos_right hb (sq_pos_of_ne_zero ne)).not_ge (by linarith only [u])

noncomputable def up (m : ℕ) (b : ℝ) (P : ℂ[X]) : ℂ[X] :=
  C (((b:ℂ)-m)⁻¹) * (C (b:ℂ)*(X*P)-(X^2-1)*P.derivative)

lemma leading (m : ℕ) (b : ℝ) (hb : (m:ℝ)<b) (P : ℂ[X]) (hm : P.Monic) (hn : P.natDegree=m) :
    (up m b P).Monic ∧ (up m b P).natDegree=m+1 := by
  have hne : (b:ℂ)-m ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hb.ne')
  have ec (n : ℕ) : (up m b P).coeff (n+1) =
      ((b:ℂ)-m)⁻¹ * (b * P.coeff n - (P.coeff n * n - P.coeff (n+2) * ((n:ℂ)+2))) := by
    have e : (X * P.derivative).coeff n = P.coeff n * n := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul,coeff_derivative];push_cast;ring
    rw [up,coeff_C_mul,coeff_sub,coeff_C_mul,coeff_X_mul,sub_mul,one_mul,
      sq,mul_assoc,coeff_sub,coeff_X_mul,e,coeff_derivative]
    push_cast
    ring
  have hdeg : (up m b P).natDegree ≤ m+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_|n) h
    · omega
    rw [ec,coeff_eq_zero_of_natDegree_lt (show P.natDegree<n by omega),
      coeff_eq_zero_of_natDegree_lt (show P.natDegree<n+2 by omega)]
    ring
  have hcoef : (up m b P).coeff (m+1) = 1 := by
    have e : P.coeff m=1 := by rw [←hn]; exact hm
    rw [ec,e,coeff_eq_zero_of_natDegree_lt (show P.natDegree < m+2 by omega)]
    field_simp
    ring
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoef,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoef];exact one_ne_zero)⟩

lemma up_eval (m : ℕ) (b : ℝ) (P : ℂ[X]) (z : ℂ) :
    (up m b P).eval z = ((b:ℂ)-m)⁻¹*((b:ℂ)*z*P.eval z-(z^2-1)*P.derivative.eval z) := by
  simp [up,mul_assoc]

lemma rise (m : ℕ) (b : ℝ) (hb : (m:ℝ)<b) (P : ℂ[X])
    (ode : ∀ z, (z^2-1)*P.derivative.derivative.eval z =
      ((b:ℂ)-2)*z*P.derivative.eval z - (m:ℂ)*(b-1-m)*P.eval z) (z : ℂ) :
    (up m b P).derivative.eval z = ((m:ℂ)+1)*P.eval z := by
  have hne : (b:ℂ)-m ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hb.ne')
  simp only [up,derivative_C,map_sub,derivative_mul,derivative_X,derivative_X_sq,derivative_one,
    eval_mul,eval_C,eval_X,eval_pow,eval_one,eval_zero,eval_add,eval_sub]
  rw [ode z]
  field_simp
  ring

lemma build (m : ℕ) (b : ℝ) (hb : 2*(m:ℝ)-1 ≤ b) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree=m ∧
      (∀ z : ℂ, P.eval z = 0 → z.re=0) ∧
      (∀ z : ℂ, (z^2-1)*P.derivative.derivative.eval z =
        (b:ℂ)*z*P.derivative.eval z - (m:ℂ)*(b+1-m)*P.eval z) ∧
      (∀ t : ℝ, P.eval (t:ℂ) = ((op3583_radial_rec m b t).1:ℂ) ∧
        P.derivative.eval (t:ℂ) = ((op3583_radial_rec m b t).2:ℂ)) := by
  induction m generalizing b with
  | zero => exact ⟨1,monic_one,natDegree_one,by simp,by simp,by simp [op3583_radial_rec]⟩
  | succ m ih =>
    push_cast at hb
    have h : (m:ℝ)<b := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hne : (b:ℂ)-m ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr h.ne')
    obtain ⟨P,hp,hn,hi,ode,hv⟩ := ih (b-2) (by linarith)
    push_cast at ode
    rw [show (b:ℂ)-2+1=b-1 by ring] at ode
    have d := rise m b h P ode
    have e : (up m b P).derivative = C ((m:ℂ)+1)*P := by
      apply Polynomial.funext
      intro z
      rw [d,eval_mul,eval_C]
    obtain ⟨h1,h2⟩ := leading m b h P hp hn
    refine ⟨up m b P,h1,h2,?_,?_,?_⟩
    · intro z hz
      rw [up_eval] at hz
      exact root_step m P hp hn hi b h z ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hne))
    · intro z
      rw [e,derivative_C_mul,eval_mul,eval_C,eval_mul,eval_C,up_eval]
      push_cast
      rw [show (b:ℂ)+1-((m:ℂ)+1)=b-m by ring]
      field_simp
      ring
    · intro t
      rw [up_eval,d,(hv t).1,(hv t).2]
      simp only [op3583_radial_rec]
      push_cast
      constructor <;> ring

lemma parity (m : ℕ) (b t : ℝ) :
    (op3583_radial_rec m b (-t)).1 = (-1:ℝ)^m * (op3583_radial_rec m b t).1 ∧
    (op3583_radial_rec m b (-t)).2 = -(-1:ℝ)^m * (op3583_radial_rec m b t).2 := by
  induction m generalizing b with
  | zero => simp [op3583_radial_rec]
  | succ m ih =>
    have h := ih (b-2)
    simp only [op3583_radial_rec] at h ⊢
    rw [h.1,h.2,pow_succ]
    constructor <;> ring
end RadialRoots

theorem op4040_radial_square_factorization {d : ℝ} (hd : 2 ≤ d) {p j : ℕ} (hj : j ≤ p) :
    ∃ c : Fin j → ℝ, (∀ i, 0 ≤ c i) ∧
      ∀ t : ℝ, op3583_radial_term d p j t ^ 2 = ∏ i, (t^2+c i) := by
  let b := 2*(p:ℝ)+d-3
  have h : 2*(j:ℝ)-1 ≤ b := by unfold b; linarith [show (j:ℝ) ≤ p by exact_mod_cast hj]
  obtain ⟨P,hm,hn,hi,_,he⟩ := RadialRoots.build j b h
  obtain ⟨r,hr,hf⟩ := RadialRoots.factors P j hm hn hi
  refine ⟨fun i => (r i).im^2,fun i => sq_nonneg _,fun t => ?_⟩
  apply Complex.ofReal_injective
  change (((op3583_radial_rec j b t).1^2 : ℝ) : ℂ) = _
  rw [Complex.ofReal_pow,←(he t).1,Complex.ofReal_prod]
  apply mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr (one_ne_zero : (1:ℂ)≠0)))
  have e : P.eval (-(t:ℂ)) = (-1:ℂ)^j * P.eval (t:ℂ) := by
    rw [←Complex.ofReal_neg,(he (-t)).1,(he t).1,(RadialRoots.parity j b t).1]
    push_cast
    rfl
  rw [sq,←mul_assoc,←e,hf,hf]
  rw [show (-1:ℂ)^j=∏ _i : Fin j, (-1:ℂ) by simp,←Finset.prod_mul_distrib,
      ←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have r2 : r i*r i = -(((r i).im:ℂ)^2) := by
    apply Complex.ext <;> simp [sq,Complex.mul_re,Complex.mul_im,hr]
  push_cast
  linear_combination r2
