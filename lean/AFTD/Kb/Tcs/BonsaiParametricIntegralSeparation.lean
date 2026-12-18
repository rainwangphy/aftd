import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPolynomialPrimitive
import AFTD.Kb.Tcs.BonsaiAffinePowerTransport
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_parametric_integral_separation

Topic: combinatorics   Node: 2381c4bdf2fc

Provenance: helper lemma. For OP-3598, arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7. The parameter-field criterion is used with mixed background forests.

Let P,Q be strictly increasing real polynomials of equal degree on [0,1] starting at one with equal final values, and let C,D be positive polynomial weights on [0,1]. Suppose X belongs to the field generated over the reals by P and the primitive of C vanishing at zero. If the weighted power integrals for P and Q differ by u+kv for every natural exponent k, then P=Q and C=D.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiParam
open Polynomial
noncomputable section
local notation "K" => RatFunc ℝ
local notation "ι" => algebraMap ℝ[X] (RatFunc ℝ)

lemma degree_divides (M : IntermediateField ℝ K) (P : ℝ[X]) (hp : ι P ∈ M) :
    Module.finrank M K ∣ P.natDegree := by
  have h : IntermediateField.adjoin ℝ {ι P} ≤ M :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hp)
  have e := IntermediateField.finrank_dvd_of_le_left h
  rw [RatFunc.finrank_eq_max_natDegree,RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap,natDegree_one,max_eq_left (Nat.zero_le _)] at e
  exact e

lemma rationals (P R : ℝ[X]) (hg : Nat.Coprime P.natDegree R.natDegree) :
    ι X ∈ IntermediateField.adjoin ℝ {ι P, ι R} := by
  let M := IntermediateField.adjoin ℝ {ι P, ι R}
  have a : ι P ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
  have b : ι R ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
  have h := Nat.dvd_gcd (degree_divides M P a) (degree_divides M R b)
  rw [hg.gcd_eq_one] at h
  have e := IntermediateField.finrank_eq_one_iff_eq_top.mp (Nat.eq_one_of_dvd_one h)
  change ι X ∈ M
  rw [e]
  trivial

local notation "I" => Set.Icc (0:ℝ) 1
def agree (P Q A B : ℝ[X]) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, P.eval x = Q.eval y → A.eval x = B.eval y

lemma lift (P Q R S : ℝ[X]) (h : agree P Q R S)
    (z : K) (hz : z ∈ Algebra.adjoin ℝ {ι P,ι R}) :
    ∃ A B : ℝ[X], z = ι A ∧ agree P Q A B := by
  induction hz using Algebra.adjoin_induction with
  | mem z h' =>
    rcases (show z = ι P ∨ z = ι R from by simpa using h') with rfl|rfl
    · exact ⟨P,Q,rfl,fun x _ y _ e => e⟩
    exact ⟨R,S,rfl,h⟩
  | algebraMap t =>
    exact ⟨C t,C t,IsScalarTower.algebraMap_apply ℝ ℝ[X] K t,
      fun x _ y _ _ => by simp⟩
  | add z w _ _ iz iw =>
    obtain ⟨A,B,rfl,a⟩ := iz
    obtain ⟨U,V,rfl,b⟩ := iw
    exact ⟨A+U,B+V,(map_add ι _ _).symm,fun x hx y hy e => by
      rw [eval_add,eval_add,a x hx y hy e,b x hx y hy e]⟩
  | mul z w _ _ iz iw =>
    obtain ⟨A,B,rfl,a⟩ := iz
    obtain ⟨U,V,rfl,b⟩ := iw
    exact ⟨A*U,B*V,(map_mul ι _ _).symm,fun x hx y hy e => by
      rw [eval_mul,eval_mul,a x hx y hy e,b x hx y hy e]⟩

lemma infiniteUnit : Set.Infinite I := Set.Icc_infinite zero_lt_one

lemma cover (P Q : ℝ[X]) (pm : StrictMonoOn (fun x => P.eval x) I)
    (p0 : P.eval 0 = Q.eval 0) (p1 : P.eval 1 = Q.eval 1)
    (x : ℝ) (hx : x ∈ I) : ∃ y ∈ I, P.eval x = Q.eval y := by
  have mem : P.eval x ∈ Set.Icc (Q.eval 0) (Q.eval 1) := by
    rw [←p0,←p1]
    exact ⟨pm.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) hx hx.1,
      pm.monotoneOn hx (Set.right_mem_Icc.mpr zero_le_one) hx.2⟩
  obtain ⟨y,hy,h⟩ := intermediate_value_Icc zero_le_one Q.continuous.continuousOn mem
  exact ⟨y,hy,h.symm⟩

lemma rationalGraph (P Q R S : ℝ[X]) (hg : ι X ∈ IntermediateField.adjoin ℝ {ι P, ι R})
    (h : agree P Q R S)
    (left : ∀ x ∈ I, ∃ y ∈ I, P.eval x = Q.eval y) :
    ∃ A B : ℝ[X], B ≠ 0 ∧
      ∀ x ∈ I, ∀ y ∈ I, P.eval x = Q.eval y → B.eval y * x = A.eval y := by
  obtain ⟨a,ha,b,hb,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  obtain ⟨U,A,rfl,ea⟩ := lift P Q R S h a ha
  obtain ⟨V,B,rfl,eb⟩ := lift P Q R S h b hb
  have nz : V ≠ 0 := by
    intro zv
    rw [zv,map_zero,div_zero] at e
    exact RatFunc.algebraMap_ne_zero X_ne_zero e
  have eq : V * X = U := by
    apply RatFunc.algebraMap_injective ℝ
    rw [map_mul,mul_comm]
    exact (eq_div_iff (RatFunc.algebraMap_ne_zero nz)).mp e
  refine ⟨A,B,?_,fun x hx y hy hxy => ?_⟩
  · intro z
    apply nz
    apply eq_of_infinite_eval_eq _ _
    apply infiniteUnit.mono
    intro x hx
    obtain ⟨y,hy,hxy⟩ := left x hx
    change V.eval x = (0 : ℝ[X]).eval x
    rw [eb x hx y hy hxy,z,eval_zero,eval_zero]
  rw [←eb x hx y hy hxy,←ea x hx y hy hxy,←eq,eval_mul,eval_X]
lemma polynomialGraph (P Q A B : ℝ[X]) (hP : 0 < P.natDegree) (hb : B ≠ 0)
    (he : ∀ y ∈ I, ∃ x : ℝ, B.eval y * x = A.eval y ∧ P.eval x = Q.eval y) :
    ∃ G : ℝ[X], B*G = A ∧ P.comp G = Q := by
  let W : ℝ[X][X] := P.map (C : ℝ →+* ℝ[X]) - C Q
  have hW : IsUnit W.leadingCoeff := by
    have h : (C Q).natDegree < (P.map (C : ℝ →+* ℝ[X])).natDegree := by
      rw [natDegree_C,natDegree_map]
      exact hP
    unfold W
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h),leadingCoeff_map]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
      (by intro z; simp [z] at hP : P ≠ 0))).map C
  have van : (W.scaleRoots B).eval A = 0 := by
    apply eq_of_infinite_eval_eq _ _
    apply infiniteUnit.mono
    intro y hy
    obtain ⟨x,hx,hxy⟩ := he y hy
    change evalRingHom y ((W.scaleRoots B).eval A) = eval y 0
    rw [←eval₂_at_apply,coe_evalRingHom,←hx,eval_zero]
    change (W.scaleRoots B).eval₂ (evalRingHom y) (evalRingHom y B * x) = 0
    rw [scaleRoots_eval₂_mul]
    have co : (evalRingHom y).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by
      ext a; simp
    unfold W
    rw [eval₂_sub,eval₂_map,co,eval₂_C]
    change _ * (P.eval x - Q.eval y) = 0
    rw [hxy,sub_self,mul_zero]
  let t := ι A / ι B
  have bt : ι B * t = ι A := mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hb)
  have ht : aeval t W = 0 := by
    have z := scaleRoots_eval₂_mul (p := W) ι t B
    rw [bt,eval₂_at_apply,van,map_zero] at z
    exact (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hb))
  obtain ⟨G,hG⟩ := IsFractionRing.isInteger_of_isUnit_den
    (isUnit_of_dvd_unit (den_dvd_of_is_root ht) hW)
  refine ⟨G,?_,?_⟩
  · apply RatFunc.algebraMap_injective ℝ
    rw [map_mul,hG,bt]
  have v : W.eval G = 0 := by
    apply RatFunc.algebraMap_injective ℝ
    rw [map_zero,←eval₂_at_apply,hG]
    exact ht
  unfold W at v
  rw [eval_sub,eval_C,eval_map] at v
  exact sub_eq_zero.mp v

lemma on_interval (G B : ℝ[X]) (hb : B ≠ 0)
    (good : ∀ y ∈ I, B.eval y ≠ 0 → G.eval y ∈ I) :
    ∀ y ∈ I, G.eval y ∈ I := by
  have fin : Set.Finite {y | B.eval y = 0} := by
    by_contra h
    apply hb
    apply eq_of_infinite_eval_eq _ _
    simpa using (show Set.Infinite {y | B.eval y = 0} from h)
  have ds := dense_univ.sdiff_finite fin
  let J := Set.Ioo (0:ℝ) 1 ∩ (Set.univ \ {y | B.eval y = 0})
  have sub : Set.Ioo (0:ℝ) 1 ⊆ closure J :=
    fun x hx => isOpen_Ioo.inter_closure ⟨hx,ds x⟩
  have cov : I ⊆ closure J := by
    rw [←closure_Ioo zero_ne_one]
    exact closure_minimal sub isClosed_closure
  exact closure_minimal (s:=J) (t:=G.eval ⁻¹' I)
    (fun x hx => good x (Set.Ioo_subset_Icc_self hx.1) hx.2.2)
    (isClosed_Icc.preimage G.continuous) |> fun z => Set.Subset.trans cov z

lemma rigid (P Q R S : ℝ[X]) (hd : P.natDegree = Q.natDegree)
    (hg : ι X ∈ IntermediateField.adjoin ℝ {ι P, ι R})
    (pm : StrictMonoOn (fun x => P.eval x) I) (qm : StrictMonoOn (fun x => Q.eval x) I)
    (p0 : P.eval 0 = Q.eval 0) (p1 : P.eval 1 = Q.eval 1)
    (h : agree P Q R S) : P = Q ∧ R = S := by
  have z : (0:ℝ) ∈ I := Set.left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := Set.right_mem_Icc.mpr zero_le_one
  have dp : 0 < P.natDegree := by
    by_contra! h0
    have ne : P.eval 0 < P.eval 1 := pm z o zero_lt_one
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0),eval_C,eval_C] at ne
    exact lt_irrefl _ ne
  obtain ⟨A,B,hb,e⟩ := rationalGraph P Q R S hg h (cover P Q pm p0 p1)
  have right := cover Q P qm p0.symm p1.symm
  obtain ⟨G,eq,comp⟩ := polynomialGraph P Q A B dp hb (by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := right y hy
    exact ⟨x,e x hx y hy hxy.symm,hxy.symm⟩)
  have ran : ∀ y ∈ I, G.eval y ∈ I := by
    refine on_interval G B hb ?_
    intro y hy n
    obtain ⟨x,hx,hxy⟩ := right y hy
    have u := e x hx y hy hxy.symm
    rw [←eq,eval_mul] at u
    rw [←mul_left_cancel₀ n u]
    exact hx
  have lin : G.natDegree = 1 := by
    rw [←comp,natDegree_comp] at hd
    exact Nat.eq_of_mul_eq_mul_left dp (hd.symm.trans (Nat.mul_one _).symm)
  have zero : G.eval 0 = 0 := pm.injOn (ran _ z) z (by
    change P.eval (G.eval 0) = P.eval 0
    rw [←eval_comp,comp,p0])
  have one : G.eval 1 = 1 := pm.injOn (ran _ o) o (by
    change P.eval (G.eval 1) = P.eval 1
    rw [←eval_comp,comp,p1])
  obtain ⟨a,ha,b,rfl⟩ := natDegree_eq_one.mp lin
  simp at zero one
  have ea : a = 1 := by linarith
  have ep : P = Q := by simpa [ea,zero] using comp
  refine ⟨ep,eq_of_infinite_eval_eq _ _ (infiniteUnit.mono fun x hx => ?_)⟩
  exact h x hx x hx (by rw [ep])
end
end BonsaiParam

theorem bonsai_parametric_integral_separation (P Q C D : Polynomial ℝ)
    (hp : P.natDegree = Q.natDegree) 
    (hg : ∀ R : Polynomial ℝ, Polynomial.derivative R = C → R.eval 0 = 0 →
      algebraMap (Polynomial ℝ) (RatFunc ℝ) Polynomial.X ∈ IntermediateField.adjoin ℝ
        {algebraMap (Polynomial ℝ) (RatFunc ℝ) P, algebraMap (Polynomial ℝ) (RatFunc ℝ) R})
    (pm : StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
    (qm : StrictMonoOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1))
    (p0 : P.eval 0 = 1) (q0 : Q.eval 0 = 1) (top : P.eval 1 = Q.eval 1)
    (c : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < C.eval x)
    (d : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < D.eval x)
    (u v : ℝ) (eq : ∀ k : ℕ,
      (∫ x in (0:ℝ)..1, C.eval x * (P.eval x)^k) -
      (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k) = u + k * v) :
    P = Q ∧ C = D := by
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  obtain ⟨R,dr,er,ir⟩ := bonsai_polynomial_primitive C (by
    intro e; have l := c 0 z; simp [e] at l)
  obtain ⟨S,_,es,jr⟩ := bonsai_polynomial_primitive D (by
    intro e; have l := d 0 z; simp [e] at l)
  have mt := bonsai_affine_power_transport P Q C D pm qm p0 q0 top u v eq
  have h : BonsaiParam.agree P Q R S := by
    intro x hx y hy hxy
    rw [ir,jr,mt x hx y hy hxy]
  obtain ⟨e,r⟩ := BonsaiParam.rigid P Q R S hp (hg R er (by simp [ir]))
    pm qm (p0.trans q0.symm) top h
  exact ⟨e,by rw [←er,←es,r]⟩
