import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTrunkGenericParameter
import AFTD.Kb.Tcs.BonsaiForestOmissionRay
import AFTD.Kb.Tcs.BonsaiBackgroundForestRigidity
import AFTD.Kb.Tcs.BonsaiParametricIntegralSeparation
import AFTD.Kb.Tcs.BonsaiAffinePowerTransport
import AFTD.Kb.Tcs.BonsaiPolynomialPrimitive
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.BonsaiForestTransformData
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.LoomisMuBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisMuAuxContinuous
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_marked_omission_ray

Topic: combinatorics   Node: e4f26c3f4f88

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2257. A step toward recovering all small descendant trees across a gap in subtree sizes, extending bonsai_bounded_branch_window. Experiment 66751.

For two rooted ancestor orders on Fin n take repeated forests U,Y and fixed forests V,Z. Multiply each omission polynomial by (1+t) to its mark count, respectively a,b and c,d. Suppose the two repeated sizes including marks are equal and positive, and the two fixed sizes including marks are equal. For every natural m form the product of the fixed polynomial and the mth power of the repeated polynomial. If the two omission integrals at the resulting total size plus one agree in every coefficient of index below this parameter, then c=d and the transforms of the fixed forests agree at every real z.
-/

namespace BonsaiStem
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℝ
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)
local notation "I" => Set.Icc (0:ℝ) 1

def same (P Q W D : R) : Prop :=
  ∀ k : ℕ, (∫ x in (0:ℝ)..1, W.eval x * (P.eval x)^k) =
           (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k)

lemma shift (P Q W D : R) (e : same P Q W D) (f : R) :
    (∫ x in (0:ℝ)..1, W.eval x * f.eval (P.eval x)) =
    (∫ x in (0:ℝ)..1, D.eval x * f.eval (Q.eval x)) := by
  have ct (p w f : R) : Continuous (fun x => w.eval x * f.eval (p.eval x)) :=
    w.continuous.mul (f.continuous.comp p.continuous)
  induction f using Polynomial.induction_on' with
  | add f g ih jh =>
    simp only [eval_add,mul_add]
    rw [intervalIntegral.integral_add ((ct P W f).intervalIntegrable _ _)
        ((ct P W g).intervalIntegrable _ _),
      intervalIntegral.integral_add ((ct Q D f).intervalIntegrable _ _)
        ((ct Q D g).intervalIntegrable _ _),ih,jh]
  | monomial k r =>
    simp only [eval_monomial,show ∀ x y : ℝ, x*(r*y)=r*(x*y) by intros; ring]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,e k]

lemma transport (P Q W D : R) (e : same P Q W D)
    (pm : StrictMonoOn (fun x => P.eval x) I) (qm : StrictMonoOn (fun x => Q.eval x) I)
    (p0 : P.eval 0 = Q.eval 0) (p1 : P.eval 1 = Q.eval 1) :
    ∀ x ∈ I, ∀ y ∈ I, P.eval x = Q.eval y →
      (∫ t in (0:ℝ)..x, W.eval t) = ∫ t in (0:ℝ)..y, D.eval t := by
  let b := 1-P.eval 0
  have sm (p : R) (m : StrictMonoOn (fun x => p.eval x) I) :
      StrictMonoOn (fun x => (p+C b).eval x) I := by
    intro x hx y hy xy
    simp only [eval_add,eval_C,add_lt_add_iff_right]
    exact m hx hy xy
  have h (k : ℕ) := shift P Q W D e ((X + C b)^k)
  simp only [eval_pow,eval_add,eval_X,eval_C] at h
  intro x hx y hy xy
  refine bonsai_affine_power_transport (P+C b) (Q+C b) W D (sm P pm) (sm Q qm)
    (by simp [b]) (by simp [b,p0]) (by simp [p1]) 0 0 ?_ x hx y hy (by simp [xy])
  intro k
  simp only [eval_add,eval_C,h k,sub_self,mul_zero,add_zero]

lemma separate (P Q W D : R) (hd : P.natDegree = Q.natDegree) (e : same P Q W D)
    (pm : StrictMonoOn (fun x => P.eval x) I) (qm : StrictMonoOn (fun x => Q.eval x) I)
    (p0 : P.eval 0 = Q.eval 0) (p1 : P.eval 1 = Q.eval 1) (nw : W ≠ 0) (nd : D ≠ 0)
    (hg : P=Q ∨ ∀ L : R, derivative L = W →
      ι X ∈ IntermediateField.adjoin ℝ {ι P,ι L}) : P = Q ∧ W = D := by
  obtain ⟨L,_,er,ir⟩ := bonsai_polynomial_primitive W nw
  obtain ⟨M,_,es,jr⟩ := bonsai_polynomial_primitive D nd
  have mt := transport P Q W D e pm qm p0 p1
  have h : BonsaiParam.agree P Q L M := by
    intro x hx y hy hxy
    rw [ir,jr,mt x hx y hy hxy]
  have pr : P = Q ∧ L = M := by
    rcases hg with eq|g
    · refine ⟨eq,eq_of_infinite_eval_eq _ _ (BonsaiParam.infiniteUnit.mono fun x hx => ?_)⟩
      exact h x hx x hx (by rw [eq])
    exact BonsaiParam.rigid P Q L M hd (g _ er) pm qm p0 p1 h
  exact ⟨pr.1,by rw [←er,←es,pr.2]⟩

variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V Y Z : Finset (Fin n)}
def T (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (a : ℕ) (z : ℝ) :=
  X^a * bonsai_forest_transform A U z

lemma data (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (a : ℕ)
    {z : ℝ} (hz : 0 < z) :
    T A U a z ≠ 0 ∧ (T A U a z).natDegree = a+U.card ∧
    (T A U a z).eval 0 = (0:ℝ)^a ∧ (T A U a z).eval 1 = (1+z)^U.card ∧
    (0 < a+U.card → StrictMonoOn (fun x => (T A U a z).eval x) I) := by
  obtain ⟨d,o,t,p,m⟩ := bonsai_forest_transform_data hA U hz
  have nz : bonsai_forest_transform A U z ≠ 0 := by intro e; simp [e] at o
  unfold T
  refine ⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) nz,?_,?_,?_,?_⟩
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow,d]
  · rw [eval_mul,eval_pow,eval_X,o,mul_one]
  · rw [eval_mul,eval_pow,eval_X,t,one_pow,one_mul]
  intro ne x hx y hy l
  dsimp only
  rw [eval_mul,eval_mul,eval_pow,eval_pow,eval_X,eval_X]
  by_cases h : U.Nonempty
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 l.le a) (p x hx).le).trans_lt
      (mul_lt_mul_of_pos_left (m h hx hy l) (pow_pos (hx.1.trans_lt l) _))
  rw [Finset.not_nonempty_iff_eq_empty.mp h] at ne ⊢
  simp only [Finset.card_empty,add_zero] at ne
  simpa [bonsai_forest_transform] using (pow_lt_pow_left₀ l hx.1 ne.ne')

lemma directed (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (a c : ℕ) (du : U.card = Y.card) (pos : 0 < a+U.card)
    (g : (0 < a ∧ (U.Nonempty ∨ V.Nonempty)) ∨ (a=0 ∧ BonsaiRig.edge A U) ∨
      (∀ z : ℝ, T A U a z = T B Y a z))
    (eq : ∀ z : ℝ, 0 < z → same (T A U a z) (T B Y a z) (T A V c z) (T B Z c z)) :
    ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  have aux : ∃ bad : Set ℝ, bad.Finite ∧ ∀ z : ℝ, 0 < z → z ∉ bad →
      T A U a z = T B Y a z ∨ ∀ L : R, derivative L = T A V c z →
        ι X ∈ IntermediateField.adjoin ℝ {ι (T A U a z),ι L} := by
    rw [←or_assoc] at g
    rcases g with q|q
    · obtain ⟨bad,fin,p⟩ := BonsaiFixed.generic hA U V a c q
      exact ⟨bad,fin,fun z hz nz => .inr (p z hz nz)⟩
    exact ⟨∅,Set.finite_empty,fun z _ _ => .inl (q z)⟩
  obtain ⟨bad,fin,b⟩ := aux
  refine BonsaiRig.read _ ((Set.Ioi_infinite (0:ℝ)).sdiff fin) ?_
  intro z hz
  have h : 0 < z := hz.1
  obtain ⟨_,d,p,q,m⟩ := data hA U a h
  obtain ⟨_,f,o,t,r⟩ := data hB Y a h
  have ep := separate _ _ _ _ (d.trans (by rw [du,f])) (eq z h)
    (m pos) (r (by rwa [←du])) (p.trans o.symm) (by rw [q,t,du])
    (data hA V c h).1 (data hB Z c h).1 (b z h hz.2)
  exact mul_left_cancel₀ (pow_ne_zero c X_ne_zero) ep.2

lemma readBack (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (a c : ℕ) (du : U.card = Y.card) (dv : V.card = Z.card) (pos : 0 < a+U.card)
    (eq : ∀ z : ℝ, 0 < z → same (T A U a z) (T B Y a z) (T A V c z) (T B Z c z)) :
    ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  by_cases p : 0 < a
  · by_cases h : U.Nonempty ∨ V.Nonempty
    · exact directed hA hB a c du pos (.inl ⟨p,h⟩) eq
    have hv := Finset.not_nonempty_iff_eq_empty.mp (not_or.mp h).2
    have hz : Z = ∅ := Finset.card_eq_zero.mp (by rw [←dv,hv,Finset.card_empty])
    simp [hv,hz,bonsai_forest_transform]
  have az : a=0 := by omega
  by_cases e : BonsaiRig.edge A U
  · exact directed hA hB a c du pos (.inr (.inl ⟨az,e⟩)) eq
  by_cases f : BonsaiRig.edge B Y
  · have rev := directed (U:=Y) (Y:=U) (V:=Z) (Z:=V) hB hA a c du.symm (by rwa [←du])
      (.inr (.inl ⟨az,f⟩)) (fun z hz k => (eq z hz k).symm)
    exact fun z => (rev z).symm
  apply directed hA hB a c du pos _ eq
  right; right
  intro z
  rw [T,T,BonsaiRig.star hA e,BonsaiRig.star hB f,du]

end
end BonsaiStem

namespace BonsaiMark
open Polynomial Finset BonsaiStem BonsaiOmit
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℚ
local notation "S" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
local notation "om" => bonsai_forest_omissions
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V Y Z : Finset (Fin n)}

def addMarked (c : ℕ) (p : S) := C ((1+X:R)^c) * p
def weighted (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ) :=
  bonsai_omission_integral ((c+V.card) + m*(a+U.card) + 1)
    (addMarked c (om A V) * addMarked a (om A U)^m)
def rest (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ) :=
  bonsai_omission_integral ((c+m*a) + (V.card+m*U.card) + 1) (om A V * (om A U)^m)

lemma index (a c d b m : ℕ) : c+b + m*(a+d) = c+m*a + (b+m*d) := by ring

lemma factor (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ) :
    weighted A U V a c m = (1+X)^(c+m*a) * rest A U V a c m := by
  have co : addMarked c (om A V) * addMarked a (om A U)^m =
      C ((1+X:R)^(c+m*a)) * (om A V * om A U ^ m) := by
    unfold addMarked
    rw [pow_add,Nat.mul_comm m a,pow_mul,mul_pow,map_mul,map_pow]
    simp only [map_pow]
    ring
  rw [weighted,index,co,rest,bonsai_omission_integral,bonsai_omission_integral,mul_sum]
  simp only [coeff_C_mul,mul_assoc]

lemma reflected (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ)
    (z : ℝ) (hz : z ≠ 0) :
    realZ z (rest A U V a c m) =
      (z⁻¹)^(V.card+m*U.card) *
        ∫ x in (0:ℝ)..1, (T A V c z).eval x * ((T A U a z).eval x)^m := by
  have du := (bounds A U).1
  have dv := (bounds A V).1
  have db : ((om A V * om A U ^ m).map (realZ z)).natDegree ≤ V.card + m*U.card :=
    natDegree_map_le.trans (natDegree_mul_le_of_le dv (natDegree_pow_le_of_le m du))
  have ex (p : Polynomial ℝ) (h : p.natDegree ≤ V.card+m*U.card) :
      reflect ((c+m*a)+(V.card+m*U.card)) p = X^(c+m*a)*reflect (V.card+m*U.card) p := by
    have t := reflect_mul (1:Polynomial ℝ) p (F:=c+m*a) (by simp) h
    have e : reflect (c+m*a) (1:Polynomial ℝ) = X^(c+m*a) := by simp
    rwa [one_mul,e] at t
  rw [rest,read_int _ _ _ ((natDegree_mul_le_of_le dv (natDegree_pow_le_of_le m du)).trans (Nat.le_add_left _ _)),ex _ db,
      Polynomial.map_mul,Polynomial.map_pow,
      reflect_mul _ _ (natDegree_map_le.trans dv) (natDegree_pow_le_of_le m (natDegree_map_le.trans du)),
      pow_rev _ (natDegree_map_le.trans du),one_block _ _ _ hz,one_block _ _ _ hz]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  simp only [T,eval_mul,eval_pow,eval_X,eval_C,pow_add,mul_pow,←pow_mul]
  rw [Nat.mul_comm m a,Nat.mul_comm m U.card]
  ring

lemma nonzero (hA : is_bonsai_ancestor_order A) (U V : Finset (Fin n)) (a c m : ℕ) :
    realZ (-1) (rest A U V a c m) ≠ 0 := by
  rw [reflected _ _ _ _ _ _ _ (by norm_num)]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt ?_)
  have sp (W : Finset (Fin n)) :
      ∃ r : ℕ, bonsai_forest_transform A W (-1) = (1-X)^r := by
    rw [←bonsai_forest_family_eval]
    exact (bonsai_forest_family_signature hA W).2.2.2.2.1
  obtain ⟨r,hr⟩ := sp V
  obtain ⟨s,hs⟩ := sp U
  simp only [T,hs,hr,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
  apply intervalIntegral.integral_pos zero_lt_one
  · fun_prop
  · intro x hx
    have t := hx.1
    have u := sub_nonneg.mpr hx.2
    positivity
  exact ⟨1/2,by norm_num,by norm_num; positivity⟩

lemma compareCount {p q : R} {a b : ℕ}
    (eq : (1+X)^a * p = (1+X)^b * q)
    (l : realZ (-1) p ≠ 0) : b ≤ a := by
  by_contra! lt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have hk : 0 < k := by omega
  rw [pow_add,mul_assoc] at eq
  have z : (1+X:R) ≠ 0 := by
    intro h
    have t := congrArg (eval 0) h
    simp at t
  have e := mul_left_cancel₀ (pow_ne_zero a z) eq
  apply l
  rw [e,map_mul,map_pow,show realZ (-1) (1+X) = 0 by simp [realZ],zero_pow hk.ne',zero_mul]

lemma boundMark (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (a : ℕ) :
    (σ (addMarked a (om A U))).natDegree ≤ a+U.card := by
  rw [addMarked,map_mul,Bivariate.swap_C]
  refine natDegree_mul_le_of_le (natDegree_map_le.trans ?_) (bounds A U).2
  simpa using natDegree_pow_le_of_le a
    (show (1+X:R).natDegree ≤ 1 by exact natDegree_add_le_of_degree_le (by simp) (by simp))

lemma boundProd (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ) :
    (σ (addMarked c (om A V) * addMarked a (om A U)^m)).natDegree ≤ c+V.card+m*(a+U.card) := by
  rw [map_mul,map_pow]
  exact natDegree_mul_le_of_le (boundMark A V c) (natDegree_pow_le_of_le m (boundMark A U a))

lemma recoverEq (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (a c b d : ℕ) (du : a+U.card = b+Y.card) (dv : c+V.card = d+Z.card) (pos : 0 < a+U.card)
    (eq : ∀ m : ℕ, ∀ j < c+V.card + m*(a+U.card) + 1, (weighted A U V a c m).coeff j =
      (weighted B Y Z b d m).coeff j) :
    c=d ∧ ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  have wt (m : ℕ) : weighted A U V a c m = weighted B Y Z b d m := by
    have v := eq m
    have bb := boundProd B Y Z b d m
    unfold weighted at v ⊢
    rw [←du,←dv] at v bb ⊢
    exact recover _ _ _ (boundProd A U V a c m) bb v
  simp_rw [factor] at wt
  have count (m : ℕ) : c+m*a = d+m*b :=
    le_antisymm (compareCount (wt m).symm (nonzero hB _ _ _ _ _))
      (compareCount (wt m) (nonzero hA _ _ _ _ _))
  have cd : c=d := by simpa using count 0
  subst d
  have ab : a=b := Nat.add_left_cancel (by simpa only [one_mul] using count 1 : c+a=c+b)
  subst b
  have us := Nat.add_left_cancel du
  have vs := Nat.add_left_cancel dv
  refine ⟨rfl,readBack hA hB a c us vs pos ?_⟩
  intro z hz m
  have nz : (1+X:R) ≠ 0 := by
    intro h
    have t := congrArg (eval 0) h
    simp at t
  have em := congrArg (realZ z) (mul_left_cancel₀ (pow_ne_zero _ nz) (wt m))
  rw [reflected _ _ _ _ _ _ _ hz.ne',reflected _ _ _ _ _ _ _ hz.ne',us,vs] at em
  exact mul_left_cancel₀ (by positivity) em

end
end BonsaiMark

theorem bonsai_marked_omission_ray {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V Y Z : Finset (Fin n)} (a c b d : ℕ)
    (du : a+U.card = b+Y.card) (dv : c+V.card = d+Z.card) (pos : 0 < a+U.card)
    (eq : ∀ m : ℕ, ∀ j < c+V.card + m*(a+U.card) + 1,
       (bonsai_omission_integral (c+V.card + m*(a+U.card) + 1)
        (Polynomial.C ((1+Polynomial.X : Polynomial ℚ)^c) * bonsai_forest_omissions A V *
          (Polynomial.C ((1+Polynomial.X : Polynomial ℚ)^a) * bonsai_forest_omissions A U)^m)).coeff j =
       (bonsai_omission_integral (d+Z.card + m*(b+Y.card) + 1)
        (Polynomial.C ((1+Polynomial.X : Polynomial ℚ)^d) * bonsai_forest_omissions B Z *
          (Polynomial.C ((1+Polynomial.X : Polynomial ℚ)^b) * bonsai_forest_omissions B Y)^m)).coeff j) :
    c=d ∧ ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  exact BonsaiMark.recoverEq hA hB a c b d du dv pos eq
