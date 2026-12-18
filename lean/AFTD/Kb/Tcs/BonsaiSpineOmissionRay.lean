import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiSpinePowerRigidity
import AFTD.Kb.Tcs.BonsaiForestOmissionRay
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_spine_omission_ray

Topic: combinatorics   Node: 89ce5ab57d44

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

For exterior polynomials satisfying the size and reflection specifications with ordered lists of signature factors, take equal positive marked increment sizes and equal total base sizes including exterior and marks. Agreement of all coefficients below the parameter on every ray of repetitions forces equality of fixed mark counts, ordered lists, fixed forest sizes and their transforms.
-/

namespace BonsaiFlow
open Polynomial Finset BonsaiCrown BonsaiMark BonsaiStem BonsaiSpine BonsaiOmit
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℚ
local notation "P" => Polynomial (Polynomial ℚ)
local notation "S" => Polynomial (Polynomial ℝ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
local notation "om" => bonsai_forest_omissions
local notation "ff" => bonsai_forest_family
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {d e : ℕ} {g h : P}
    {U V Y Z : Finset (Fin n)} {L M : List S}
def flow (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (g : P) (d a c m : ℕ) :=
  bonsai_omission_integral (d+(c+V.card)+m*(a+U.card)+1)
    (g * (addMarked c (om A V) * addMarked a (om A U)^m))
def plain (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (g : P) (d a c m : ℕ) :=
  bonsai_omission_integral ((c+m*a) + (d+(V.card+m*U.card)) + 1) (g * (om A V * (om A U)^m))
def full (L : List S) (W : S) (c : ℕ) (z : ℝ) := fiber (W*shape L) (c+L.length) z
lemma split (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (g : P) (d a c m : ℕ) :
    flow A U V g d a c m = (1+X)^(c+m*a) * plain A U V g d a c m := by
  have co : g * (addMarked c (om A V) * addMarked a (om A U)^m) =
      C ((1+X:R)^(c+m*a)) * (g * (om A V * om A U ^ m)) := by
    unfold addMarked
    rw [pow_add,Nat.mul_comm m a,pow_mul,mul_pow,map_mul,map_pow]
    simp only [map_pow]
    ring
  have e : d+(c+V.card)+m*(a+U.card) = c+m*a+(d+(V.card+m*U.card)) := by ring
  rw [flow,e,co,plain,bonsai_omission_integral,bonsai_omission_integral,mul_sum]
  simp only [coeff_C_mul,mul_assoc]

lemma reflectExtra (p : Polynomial ℝ) (a d : ℕ) (bd : p.natDegree ≤ d) :
    reflect (a+d) p = X^a * reflect d p := by
  have t := reflect_mul (1:Polynomial ℝ) p (F:=a) (by simp) bd
  simpa using t

lemma read (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ)
    (sg : specs g d) (rg : reflects g d L) (z : ℝ) (hz : z ≠ 0) :
    realZ z (plain A U V g d a c m) =
      (z⁻¹)^(d+(V.card+m*U.card)) *
        ∫ x in (0:ℝ)..1, (full L (ff A V) c z).eval x * ((T A U a z).eval x)^m := by
  have du := (bounds A U).1
  have dv := (bounds A V).1
  have b := natDegree_mul_le_of_le dv (natDegree_pow_le_of_le m du)
  have bc := natDegree_mul_le_of_le sg.2.1 b
  rw [plain,read_int _ _ _ (bc.trans (Nat.le_add_left _ _)),reflectExtra _ _ _ (natDegree_map_le.trans bc),
      Polynomial.map_mul,reflect_mul _ _ (natDegree_map_le.trans sg.2.1) (natDegree_map_le.trans b),
      rg z hz,Polynomial.map_mul,Polynomial.map_pow,
      reflect_mul _ _ (natDegree_map_le.trans dv) (natDegree_pow_le_of_le m (natDegree_map_le.trans du)),
      pow_rev _ (natDegree_map_le.trans du),one_block _ _ _ hz,one_block _ _ _ hz]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  simp only [T,full,fiber,Polynomial.map_mul,bonsai_forest_family_eval,eval_mul,eval_pow,
    eval_X,eval_C,pow_add,mul_pow,←pow_mul]
  rw [Nat.mul_comm m a,Nat.mul_comm m U.card]
  ring

lemma positive (ha : is_bonsai_ancestor_order A) (U V : Finset (Fin n))
    (a c m : ℕ) (sg : specs g d) (rg : reflects g d L) :
    realZ (-1) (plain A U V g d a c m) ≠ 0 := by
  rw [read _ _ _ _ _ _ sg rg _ (by norm_num)]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt ?_)
  obtain ⟨r,hr⟩ := (bonsai_forest_family_signature ha V).2.2.2.2.1
  obtain ⟨s,hs⟩ := (bonsai_forest_family_signature ha U).2.2.2.2.1
  simp only [T,full,fiber,Polynomial.map_mul,←bonsai_forest_family_eval,hs,hr,shade,mul_one,
    eval_mul,eval_pow,eval_sub,eval_one,eval_X]
  apply intervalIntegral.integral_pos zero_lt_one
  · fun_prop
  · intro x hx
    have t := hx.1
    have u := sub_nonneg.mpr hx.2
    positivity
  exact ⟨1/2,by norm_num,by norm_num; positivity⟩

lemma sizeBd (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (a c m : ℕ) (sg : specs g d) :
    (σ (g * (addMarked c (om A V) * addMarked a (om A U)^m))).natDegree ≤
      d+(c+V.card)+m*(a+U.card) := by
  rw [map_mul,Nat.add_assoc d]
  exact natDegree_mul_le_of_le sg.2.2.1 (boundProd A U V a c m)

lemma readSpine (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (sg : specs g d) (sh : specs h e) (rg : reflects g d L) (rh : reflects h e M)
    (rl : reg L) (rm : reg M)
    (a c b f : ℕ) (du : a+U.card=b+Y.card) (dv : d+(c+V.card)=e+(f+Z.card))
    (pos : 0 < a+U.card)
    (eq : ∀ m : ℕ, ∀ j < d+(c+V.card) + m*(a+U.card) + 1,
      (flow A U V g d a c m).coeff j = (flow B Y Z h e b f m).coeff j) :
    c=f ∧ L=M ∧ V.card=Z.card ∧ ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  have wt (m : ℕ) : flow A U V g d a c m = flow B Y Z h e b f m := by
    have v := eq m
    have bb := sizeBd B Y Z b f m sh
    unfold flow at v ⊢
    rw [←du,←dv] at v bb ⊢
    exact recover _ _ _ (sizeBd A U V a c m sg) bb v
  simp_rw [BonsaiFlow.split] at wt
  have cnt (m : ℕ) : c+m*a = f+m*b :=
    le_antisymm (compareCount (wt m).symm (positive hb _ _ _ _ _ sh rh))
      (compareCount (wt m) (positive ha _ _ _ _ _ sg rg))
  have cf : c=f := by simpa using cnt 0
  subst f
  have ab : a=b := Nat.add_left_cancel (by simpa only [one_mul] using cnt 1 : c+a=c+b)
  subst b
  have us := Nat.add_left_cancel du
  have iz : d+V.card = e+Z.card := by omega
  have pv : regular (ff A V) := ⟨_,_,bonsai_forest_family_signature ha V⟩
  have pz : regular (ff B Z) := ⟨_,_,bonsai_forest_family_signature hb Z⟩
  have test : ∀ z : ℝ, 0<z → same (T A U a z) (T B Y a z)
      (full L (ff A V) c z) (full M (ff B Z) c z) := by
    intro z hz m
    have nz : (1+X:R) ≠ 0 := by
      intro u
      have t := congrArg (eval 0) u
      simp at t
    have em := congrArg (realZ z) (mul_left_cancel₀ (pow_ne_zero _ nz) (wt m))
    have k : d+(V.card+m*U.card)=e+(Z.card+m*Y.card) := by rw [us]; omega
    rw [read _ _ _ _ _ _ sg rg _ hz.ne',read _ _ _ _ _ _ sh rh _ hz.ne',k] at em
    exact mul_left_cancel₀ (by positivity) em
  obtain ⟨_,u⟩ := identify ha hb _ _ (total pv L rl) (total pz M rm) a (c+L.length)
    (c+M.length) us pos test
  obtain ⟨p,t⟩ := isolate pv pz L M u
  refine ⟨rfl,shape_inj _ _ rl rm t,?_,?_⟩
  · rw [←(bonsai_forest_family_signature ha V).1,p,(bonsai_forest_family_signature hb Z).1]
  intro z
  rw [←bonsai_forest_family_eval,←bonsai_forest_family_eval,p]

end
end BonsaiFlow

theorem bonsai_spine_omission_ray {n : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {g h : Polynomial (Polynomial ℚ)} {d e : ℕ} {L M : List (Polynomial (Polynomial ℝ))}
    {U V Y Z : Finset (Fin n)}
    (sg : BonsaiCrown.specs g d) (sh : BonsaiCrown.specs h e)
    (rg : BonsaiCrown.reflects g d L) (rh : BonsaiCrown.reflects h e M)
    (rl : BonsaiSpine.reg L) (rm : BonsaiSpine.reg M)
    (a c b f : ℕ) (du : a+U.card=b+Y.card) (dv : d+(c+V.card)=e+(f+Z.card))
    (pos : 0 < a+U.card)
    (eq : ∀ m : ℕ, ∀ j < d+(c+V.card) + m*(a+U.card) + 1,
      (bonsai_omission_integral (d+(c+V.card)+m*(a+U.card)+1)
        (g * (BonsaiMark.addMarked c (bonsai_forest_omissions A V) *
          BonsaiMark.addMarked a (bonsai_forest_omissions A U)^m))).coeff j =
      (bonsai_omission_integral (e+(f+Z.card)+m*(b+Y.card)+1)
        (h * (BonsaiMark.addMarked f (bonsai_forest_omissions B Z) *
          BonsaiMark.addMarked b (bonsai_forest_omissions B Y)^m))).coeff j) :
    c=f ∧ L=M ∧ V.card=Z.card ∧ ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  exact BonsaiFlow.readSpine ha hb sg sh rg rh rl rm a c b f du dv pos eq
