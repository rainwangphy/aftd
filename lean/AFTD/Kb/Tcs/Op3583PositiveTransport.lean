import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583AngularActionExists
import AFTD.Kb.Tcs.Op3583LinearDerivative
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op3583_positive_transport

Topic: combinatorics   Node: ea87cdc97aa7

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

For an angular polynomial with constant one and nonnegative sum on [−1,1], radial transport from s to t≥s≥1 preserves nonnegativity. Multiply the nonconstant mode of index j by Gⱼ(t)/Gⱼ(s) and the constant by (t/s)^p. Here s=exp(x/p) and the target is exp(t/p) in the displayed logarithmic coordinates. Divide by the target radius to power p, use the radial differential equation and exclude a negative minimum on a rectangle.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4500
open Finset Filter Topology
namespace RadialTest
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4100

lemma second {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) (d : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! hn
  have hm := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero d
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h,hm] with y hy hmy
    exact le_antisymm hmy hy
  have eq := he.deriv.deriv_eq
  simp only [deriv_const'] at eq
  linarith

def op (d : ℝ) (p : ℕ) (x : ℝ) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ∃ v, (∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) ∧ HasDerivAt g v x ∧
    (x^2-1)*v - (2*p+d-3)*x*g x + (p:ℝ)*(p+d-2)*f x = r

variable {d : ℝ} {p : ℕ} {x : ℝ} {f F : ℝ → ℝ} {r R : ℝ}

lemma op.add (a : op d p x f r) (b : op d p x F R) :
    op d p x (fun y => f y+F y) (r+R) := by
  obtain ⟨g,v,h,dg,eq⟩ := a
  obtain ⟨G,V,H,dG,EQ⟩ := b
  refine ⟨fun t=>g t+G t,v+V,?_,dg.add dG,?_⟩
  · filter_upwards [h,H] with t ht Ht using ht.add Ht
  dsimp
  linear_combination eq+EQ

lemma op.scale (a : op d p x f r) (c : ℝ) :
    op d p x (fun y => c*f y) (c*r) := by
  obtain ⟨g,v,h,dg,eq⟩ := a
  refine ⟨fun t=>c*g t,c*v,?_,dg.const_mul c,?_⟩
  · filter_upwards [h] with t ht using ht.const_mul c
  dsimp
  linear_combination c*eq

lemma op.sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (h : ∀ j ∈ s, op d p x (f j) (r j)) :
    op d p x (fun y=>∑ j ∈ s, f j y) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _=>0,0,Eventually.of_forall (fun y => hasDerivAt_const y _),
      hasDerivAt_const _ _,by ring⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma op.minimum (a : op d p x f r) (hx : 1<x) (h : IsLocalMin f x)
    (z : f x=0) : 0 ≤ r := by
  obtain ⟨g,v,H,dg,e⟩ := a
  have eq : deriv f =ᶠ[𝓝 x] g := H.mono fun _ ht => ht.deriv
  have h0 := h.deriv_eq_zero
  rw [eq.self_of_nhds] at h0
  have hv := second h H.self_of_nhds.continuousAt
  rw [eq.deriv_eq,dg.deriv] at hv
  rw [←e,h0,z]
  simpa using (mul_nonneg (by nlinarith : 0 ≤ x^2-1) hv)

lemma radial (hd : 2 ≤ d) (hx : 1<x) (j : ℕ) (hj : j ≤ p) :
    op d p x (op3583_radial_term d p j)
    (((p-j:ℕ):ℝ)*(((p-j:ℕ):ℝ)+d-2)*op3583_radial_term d p j x) := by
  have h : (j:ℝ) ≤ p := by exact_mod_cast hj
  have hb : 2*(j:ℝ)-1 ≤ 2*p+d-3 := by linarith
  let g := fun t => (op3583_radial_rec j (2*p+d-3) t).2
  obtain ⟨v,dv,e⟩ := (op3583_radial_rec_ode j _ hb x hx.le).2.2.2.2
  refine ⟨g,v,?_,dv,?_⟩
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact (op3583_radial_rec_ode j _ hb t (le_of_lt ht)).2.2.2.1
  rw [e,Nat.cast_sub hj]
  unfold g op3583_radial_term
  ring

lemma power (hp : 2 ≤ p) :
    op d p x (fun y=>y^p) (-((p:ℝ)*(p-1)*x^(p-2))) := by
  refine ⟨(fun t=> (p:ℝ)*t^(p-1)),_,Eventually.of_forall (hasDerivAt_pow _),
    (hasDerivAt_pow (p-1) x).const_mul (p:ℝ),?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, p=k+2 := ⟨p-2,by omega⟩
  simp only [show k+2-1 = k+1 by omega, show k+1-1 = k by omega,show k+2-2 = k by omega,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  ring

end
end RadialTest
open Polynomial Finset in
theorem DistanceAux.RadialMinimum {d x : ℝ} {p : ℕ} (hp : 2 ≤ p) (hx : 1 < x)
    (f : ℝ → ℝ) (r : ℝ) (h : RadialTest.op d p x f r) (hr : r ≤ 0)
    (hmin : IsLocalMin (fun t => f t/t^p) x) :
    0 ≤ f x := by
  by_contra! hneg
  have px : 0<x := by linarith
  let c := -(f x/x^p)
  have pc : 0<c := neg_pos.mpr (div_neg_of_neg_of_pos hneg (by positivity))
  let F := fun t => f t+c*t^p
  have e : F x=0 := by unfold F c; field_simp; ring
  have H : IsLocalMin F x := by
    filter_upwards [hmin,lt_mem_nhds px] with t ht tp
    change f x/x^p ≤ f t/t^p at ht
    change F x ≤ F t
    rw [e]
    have pt : 0<t := tp
    have a := (le_div_iff₀ (pow_pos pt p)).mp ht
    unfold F c
    linarith
  have h' := (h.add ((RadialTest.power hp).scale c)).minimum hx H e
  have h2 : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1<p)
  have ne : 0 < c*((p:ℝ)*(p-1)*x^(p-2)) := by
    have : 0 < (p:ℝ)-1 := by linarith
    positivity
  linarith

open Polynomial Finset in
theorem DistanceAux.HarmonicPolynomial (d : ℝ) (p : ℕ) (H : ℕ → ℝ → ℝ)
    (hexp : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u)
    (m : ℕ) (hm : m ≤ p) :
    ∃ P : ℝ[X], ∀ z, H m z = P.eval z := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have ex (j : ℕ) : ∃ P : ℝ[X], j < m → ∀ z, H (m-(j+1)) z = P.eval z := by
      by_cases h : j < m
      · obtain ⟨P,hP⟩ := ih (m-(j+1)) (by omega) (by omega)
        exact ⟨P,fun _ => hP⟩
      exact ⟨0,fun hj => (h hj).elim⟩
    choose P hP using ex
    refine ⟨(1-X)^m - ∑ j ∈ range m, C (op3583_expansion_coefficient d m (j+1) 1)*P j,?_⟩
    intro z
    have h := hexp m hm z
    rw [sum_range_succ',Nat.sub_zero,show op3583_expansion_coefficient d m 0 1=1 by
      simp [op3583_expansion_coefficient,op3583_radial_rec],one_mul] at h
    rw [eval_sub,eval_pow,eval_sub,eval_one,eval_X,eval_finsetSum,h,add_sub_assoc]
    have e : (∑ j ∈ range m, eval z (C (op3583_expansion_coefficient d m (j+1) 1)*P j)) =
        ∑ j ∈ range m, op3583_expansion_coefficient d m (j+1) 1 * H (m-(j+1)) z := by
      apply sum_congr rfl
      intro j hj
      rw [eval_mul,eval_C,hP _ (mem_range.mp hj)]
    rw [e]
    ring

open Polynomial Finset in
theorem DistanceAux.ScaledRadialDecay (d : ℝ) (hd : 2 ≤ d) (p j : ℕ) (hj : j < p)
    (s t : ℝ) (hs : 1 ≤ s) (ht : s ≤ t) :
    op3583_radial_term d p j t / op3583_radial_term d p j s * (s/t)^p ≤ s/t := by
  let G := op3583_radial_term d p j
  let Q := fun t => (op3583_radial_rec j (2*p+d-3) t).2
  have hj' : (j:ℝ)+1 ≤ p := by exact_mod_cast hj
  have pp : (1:ℕ) ≤ p := by omega
  have a (x : ℝ) (hx : 1 ≤ x) :=
    op3583_radial_rec_ode j (2*p+d-3) (by linarith) x hx
  have h (x : ℝ) (hx : 1 ≤ x) :
      ∃ v, HasDerivAt (fun u => G u/u^(p-1)) v x ∧ v ≤ 0 := by
    have dG : HasDerivAt G (Q x) x := (a x hx).2.2.2.1
    have pos : 0<x := by linarith
    refine ⟨_,dG.fun_div (hasDerivAt_pow (p-1) x) (by positivity),?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have le : x*Q x ≤ (↑(p-1:ℕ):ℝ)*G x := by
      have lg : x*Q x ≤ j*G x := (a x hx).2.2.1
      rw [Nat.cast_sub pp,Nat.cast_one]
      exact lg.trans (mul_le_mul_of_nonneg_right (by linarith) (a x hx).1.le)
    apply nonpos_of_mul_nonpos_right _ pos
    have e : (↑(p-1:ℕ):ℝ)*x^(p-1-1)*x = (↑(p-1:ℕ):ℝ)*x^(p-1) := by
      cases p-1 with
      | zero => simp
      | succ k => simp [pow_succ,mul_assoc]
    nlinarith only [congrArg (fun u => G x*u) e,mul_le_mul_of_nonneg_right le (pow_pos pos (p-1)).le]
  have anti : AntitoneOn (fun u => G u/u^(p-1)) (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨v,dv,lv⟩ := h x (interior_subset hx)
    rwa [dv.deriv]
  have d := anti (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (hs.trans ht)) ht
  have ps : 0<s := by linarith
  have pt : 0<t := by linarith
  have gs : 0<G s := (a s hs).1
  change G t/G s*(s/t)^p ≤ s/t
  rw [show (s/t)^p=(s/t)^(p-1)*(s/t) by rw [←pow_succ,Nat.sub_add_cancel pp],
    ←mul_assoc,div_pow]
  apply mul_le_of_le_one_left (by positivity)
  field_simp at d ⊢
  exact d

open Polynomial Finset in
theorem DistanceAux.AngularMinimum (d : ℝ) (hd : 2 ≤ d) (P : ℝ[X]) (z : ℝ) (hz : |z| ≤ 1)
    (h : ∀ u : ℝ, |u| ≤ 1 → P.eval z ≤ P.eval u) :
    ∃ A, op3583_angular_action d z A ∧ A (fun y => P.eval y) ≤ 0 := by
  have ang (t : ℝ) : ∃ B : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d t B ∧
      B (fun y => P.eval y) = (d-1)*(t*P.derivative.eval t) -
        (1-t^2)*P.derivative.derivative.eval t := by
    obtain ⟨D,hD⟩ := op3583_linear_derivative
    let B : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => (d-1)*(t*D f t) - (1-t^2)*D (D f) t
        map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
        map_smul' := by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
    have h (f g : ℝ → ℝ) (b : ℝ) (hf : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g b t) :
        B f = (d-1)*(t*g t) - (1-t^2)*b := by
      have he : D f = g := funext fun s => hD _ _ _ (hf s)
      change (d-1)*(t*D f t) - (1-t^2)*D (D f) t = _
      rw [he,hD _ _ _ hg]
    refine ⟨B,⟨?_,?_,?_⟩,?_⟩
    · rw [h _ (fun _ => 0) 0 (fun s => hasDerivAt_const s _) (hasDerivAt_const t _)]
      ring
    · intro n
      let g := fun s : ℝ => ((n:ℝ)+1)*(1-s)^n * (-1)
      have h1 (s : ℝ) : HasDerivAt (fun u => (1-u)^(n+1)) (g s) s := by
        simpa [g] using (((hasDerivAt_id' s).const_sub 1).fun_pow (n+1))
      have h2 := ((((hasDerivAt_id' t).const_sub 1).fun_pow n).const_mul ((n:ℝ)+1)).mul_const (-1)
      rw [h _ g _ h1 h2]
      dsimp only [g]
      cases n <;> simp [pow_succ] <;> ring
    · intro n
      let g := fun s : ℝ => ((n:ℝ)+1)*s^n
      have h1 (s : ℝ) : HasDerivAt (fun u => u^(n+1)) (g s) s := by
        simpa [g] using ((hasDerivAt_id' s).fun_pow (n+1))
      have h2 := ((hasDerivAt_id' t).fun_pow n).const_mul ((n:ℝ)+1)
      rw [h _ g _ h1 h2]
      dsimp only [g]
      cases n <;> simp [pow_succ] <;> ring
    exact h _ _ _ (fun t => P.hasDerivAt t) (P.derivative.hasDerivAt t)
  obtain ⟨B,hB,e⟩ := ang z
  refine ⟨B,hB,?_⟩
  rw [e]
  have m : z*P.derivative.eval z ≤ 0 := by
    let w := fun y : ℝ => z*(1-y^2)
    have dw (y) : HasDerivAt w (-2*z*y) y := by
      convert (((hasDerivAt_pow 2 y).const_sub 1).const_mul z) using 1 <;> try rfl
      norm_num
      ring
    let f := fun y => P.eval (w y)
    have df (y) : HasDerivAt f (P.derivative.eval (w y)*(-2*z*y)) y :=
      (P.hasDerivAt (w y)).comp y (dw y)
    have mn : IsLocalMin f 0 := by
      filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with y hy
      change P.eval (w 0) ≤ P.eval (w y)
      rw [show w 0 = z by simp [w]]
      apply h
      have s : 0 ≤ 1-y^2 := by nlinarith only [hy.1,hy.2]
      exact (show |w y| ≤ |z| by
        rw [show w y=z*(1-y^2) by rfl,abs_mul,abs_of_nonneg s]
        exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)).trans hz
    have x := RadialTest.second mn (df 0).continuousAt
    have y := ((P.derivative.hasDerivAt (w 0)).comp 0 (dw 0)).mul
      ((hasDerivAt_id' (0:ℝ)).const_mul (-2*z))
    rw [deriv_eq df] at x
    have q : HasDerivAt (fun t => P.derivative.eval (w t)*(-2*z*t)) _ 0 := y
    rw [q.deriv] at x
    simp [w] at x
    linarith
  have g : 0 ≤ (1-z^2)*P.derivative.derivative.eval z := by
    rcases hz.eq_or_lt with hz|hz
    · rw [show z^2=1 by rw [←sq_abs,hz,one_pow],sub_self,zero_mul]
    have mn : IsLocalMin (fun y => P.eval y) z := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with y hy
      exact h y (abs_lt.mpr hy).le
    have x := RadialTest.second mn (P.hasDerivAt z).continuousAt
    rw [deriv_eq (fun y => P.hasDerivAt y),(P.derivative.hasDerivAt z).deriv] at x
    exact mul_nonneg (by nlinarith only [(abs_lt.mp hz).1,(abs_lt.mp hz).2]) x
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ d-1) m).trans g)

open Finset Filter Topology
namespace RadialTest
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4100

lemma escape {p : ℕ} {F : ℕ → ℝ → ℝ} {B : ℕ → ℝ → ℝ}
    (hc : ∀ j < p, Continuous (B j))
    (hf : ∀ j < p, Continuous (F j))
    (s t : ℝ) (hs : 0<s) (ht : s ≤ t)
    (hn : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, B j z)
    (he : ∀ j < p, F j s = 1)
    (dec : ∀ j < p, ∀ u ≥ s, 0 ≤ F j u ∧ F j u * (s/u)^p ≤ s/u)
    (z : ℝ) (hz : |z| ≤ 1)
    (hneg : (t/s)^p + ∑ j ∈ range p, B j z * F j t < 0) :
    ∃ x y : ℝ, s < x ∧ |y| ≤ 1 ∧ (∑ j ∈ range p, B j y * F j x) < 0 ∧
      (∀ z : ℝ, |z| ≤ 1 → (∑ j ∈ range p, B j y * F j x) ≤ ∑ j ∈ range p, B j z * F j x) ∧
      IsLocalMin (fun w => (∑ j ∈ range p, B j y * F j w)/w^p) x := by
  let K := Set.Icc (-1:ℝ) 1
  have hz' : z ∈ K := abs_le.mp hz
  let C := fun y => ∑ j ∈ range p, |B j y|
  have cc : Continuous C := continuous_finsetSum _ fun j hj => (hc _ (mem_range.mp hj)).abs
  obtain ⟨w,hw,cw⟩ := isCompact_Icc.exists_isMaxOn (show K.Nonempty from ⟨z,hz'⟩)
    cc.continuousOn
  have pc : 0 ≤ C w := sum_nonneg fun _ _ => abs_nonneg _
  let T := t+C w*s
  have tt : t ≤ T := le_add_of_nonneg_right (mul_nonneg pc hs.le)
  have pt := hs.trans_le ht
  have pT := pt.trans_le tt
  let L := fun (x y : ℝ) => ∑ j ∈ range p, B j y * F j x
  let r := fun a : ℝ × ℝ => L a.1 a.2/a.1^p
  let W := Set.Icc s T ×ˢ K
  have hst : (t,z) ∈ W := ⟨⟨ht,tt⟩,hz'⟩
  have cr : ContinuousOn r W := by
    have cl : Continuous (fun a : ℝ × ℝ => L a.1 a.2) := by
      apply continuous_finsetSum
      intro j hj
      exact ((hc j (mem_range.mp hj)).comp continuous_snd).mul ((hf _ (mem_range.mp hj)).comp continuous_fst)
    exact cl.continuousOn.div (continuous_fst.pow _).continuousOn
      (fun a ha => pow_ne_zero _ (hs.trans_le ha.1.1).ne')
  obtain ⟨⟨x,y⟩,⟨⟨xs,xt⟩,hy⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (show W.Nonempty from ⟨_,hst⟩) cr
  change s ≤ x at xs
  change x ≤ T at xt
  have px : 0<x := hs.trans_le xs
  have less : r (x,y) < -(1/s^p) := by
    apply lt_of_le_of_lt (hm hst)
    change L t z/t^p < _
    change (t/s)^p + L t z < 0 at hneg
    rw [div_pow] at hneg
    rw [div_lt_iff₀ (pow_pos pt _)]
    rw [neg_mul,div_mul_eq_mul_div,one_mul]
    linarith only [hneg]
  have neg : L x y * (s/x)^p < -1 := by
    change L x y/x^p < -(1/s^p) at less
    rw [div_pow]
    field_simp at less ⊢
    linarith only [less]
  have nx : s < x := by
    apply lt_of_le_of_ne xs
    intro e
    have eq : L x y = ∑ j ∈ range p, B j y := by
      apply sum_congr rfl
      intro j hj
      rw [←e,he j (mem_range.mp hj),mul_one]
    rw [eq,←e,div_self hs.ne',one_pow,mul_one] at neg
    linarith [hn y (abs_le.mpr hy)]
  have nT : x < T := by
    apply lt_of_le_of_ne xt
    intro e
    have lo : -(L x y*(s/x)^p) ≤ C y*(s/x) := by
      unfold L C
      rw [sum_mul,←sum_neg_distrib,sum_mul]
      apply sum_le_sum
      intro j hj
      have a := dec j (mem_range.mp hj) x xs
      rw [mul_assoc,←neg_mul]
      exact mul_le_mul (neg_le_abs _) a.2 (mul_nonneg a.1 (by positivity)) (abs_nonneg _)
    have up : C y*(s/x) ≤ 1 := by
      rw [←mul_div_assoc,div_le_iff₀ px,one_mul,e]
      exact le_trans (mul_le_mul_of_nonneg_right (cw hy) hs.le) (le_add_of_nonneg_left pt.le)
    linarith
  have ln : L x y<0 := by
    by_contra! h
    linarith [mul_nonneg h (show 0 ≤ (s/x)^p by positivity)]
  refine ⟨x,y,nx,abs_le.mpr hy,ln,?_,?_⟩
  · intro u hu
    have eu : (x,u) ∈ W := ⟨⟨xs,xt⟩,abs_le.mp hu⟩
    exact (div_le_div_iff_of_pos_right (pow_pos px _)).mp (hm eu)
  filter_upwards [Ioo_mem_nhds nx nT] with q hq
  exact hm (show (q,y) ∈ W from ⟨⟨hq.1.le,hq.2.le⟩,hy⟩)

end
end RadialTest

open Polynomial Finset in
theorem op3583_positive_transport (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u)
    (b : ℕ → ℝ)
    (h : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, b j * H (p-j) z) :
    ∀ z : ℝ, |z| ≤ 1 → ∀ x t : ℝ, 0 ≤ x → x ≤ t →
      0 ≤ Real.exp t/Real.exp x + ∑ j ∈ range p, b j * H (p-j) z *
        (op3583_radial_term d p j (Real.exp (t/p))/op3583_radial_term d p j (Real.exp (x/p))) := by
  classical
  intro z hz x t hx ht
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0<p)
  let s := Real.exp (x/p)
  let T := Real.exp (t/p)
  have hs : 1 ≤ s := Real.one_le_exp_iff.mpr (div_nonneg hx pp.le)
  have pos : 0<s := by linarith
  have hT : s ≤ T := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht pp.le)
  let G := fun j => op3583_radial_term (d:ℝ) p j
  let F := fun j u => G j u / G j s
  let B := fun j (y : ℝ) => b j * H (p-j) y
  have eq : (T/s)^p = Real.exp t/Real.exp x := by
    unfold T s
    rw [div_pow,←Real.exp_nat_mul,←Real.exp_nat_mul,mul_div_cancel₀ _ pp.ne',mul_div_cancel₀ _ pp.ne']
  have hp' (j : ℕ) := DistanceAux.HarmonicPolynomial d p H
    (fun m hm => hexp m hm 1 le_rfl) (p-j) (by omega)
  choose P hP using hp'
  have hc (j : ℕ) (_ : j < p) : Continuous (B j) := by
    have e : B j = fun y => b j*(P j).eval y := by ext y; exact congrArg (b j * ·) (hP _ _)
    rw [e]
    exact continuous_const.mul (P j).continuous
  have cf (j : ℕ) : Continuous (F j) := by
    suffices h : ∀ v, Continuous (fun y => (op3583_radial_rec j v y).1) ∧
        Continuous (fun y => (op3583_radial_rec j v y).2) from
      (h _).1.div_const (G j s)
    induction j with
    | zero => intro b; exact ⟨continuous_const,continuous_const⟩
    | succ k ih =>
      intro a
      obtain ⟨h1,h2⟩ := ih (a-2)
      simp only [op3583_radial_rec] at h1 h2 ⊢
      constructor <;> fun_prop
  have pg (j : ℕ) (hj : j < p) (u) (hu : 1 ≤ u) : 0<G j u :=
    op3583_radial_term_pos hd' hj.le hu
  have es (j : ℕ) (hj : j < p) : F j s = 1 := div_self (pg j hj s hs).ne'
  have dec (j : ℕ) (hj : j < p) (u : ℝ) (hu : s ≤ u) :
      0 ≤ F j u ∧ F j u*(s/u)^p ≤ s/u :=
    ⟨(div_pos (pg j hj u (hs.trans hu)) (pg j hj s hs)).le,
      DistanceAux.ScaledRadialDecay d hd' p j hj s u hs hu⟩
  rw [←eq]
  by_contra! hn
  obtain ⟨q,y,sq,hy,neg,mn,loc⟩ := RadialTest.escape hc (fun j _ => cf j) s T pos hT h es dec z hz hn
  have hq := hs.trans_lt sq
  let M := fun u => ∑ j ∈ range p, B j u * F j q
  let A := ∑ j ∈ range p, Polynomial.C (b j*F j q)*P j
  have ep (w : ℝ) : A.eval w = M w := by
    simp only [A,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,M]
    apply sum_congr rfl
    intro j hj
    unfold B
    rw [hP]
    ring
  obtain ⟨L,hL,le⟩ := DistanceAux.AngularMinimum d hd' A y hy
    (fun u hu => by rw [ep,ep]; exact mn u hu)
  have em : (fun w => A.eval w) = ∑ j ∈ range p, (b j*F j q) • H (p-j) := by
    ext w
    rw [ep]
    simp only [M,B,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro j _
    ring
  rw [em,map_sum] at le
  let f := fun u => ∑ j ∈ range p, B j y*F j u
  have test : RadialTest.op d p q f
      (∑ j ∈ range p, L ((b j*F j q) • H (p-j))) := by
    refine RadialTest.op.sum _ (fun j u => B j y*F j u) (fun j => L ((b j*F j q) • H (p-j))) ?_
    intro j hj
    rw [map_smul,smul_eq_mul,hact _ (by omega) _ _ hL]
    have a := (RadialTest.radial hd' hq j (mem_range.mp hj).le).scale (B j y/G j s)
    convert a using 1
    · ext u
      unfold F G
      ring
    unfold F B G
    ring
  exact neg.not_ge (DistanceAux.RadialMinimum hp hq f _ test le loc)
