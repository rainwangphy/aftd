import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatTransverseGroupPositive
import AFTD.Kb.Tcs.FlatObservableOvoidFamilyExists
import AFTD.Kb.Tcs.FlatTransverseSharpAttainment
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# flat_transverse_ovoid_products

Topic: quantum   Node: 0ce8dbb931f5

Provenance: helper lemma. Helper for OP-4076, flat_observable_sharp_transverse_response. Reuses the channel identity from qubit_spherical_commutator_energy and the projection calculation of flat_observable_two_sided_energy.

For the field construction of flat_observable_ovoid_family_exists in characteristic two with a primitive additive character and any parameter with character minus one, write A for the indexed normalized matrices and P for their trace projection. Then P(AᵢAⱼ)=P(AⱼAᵢ), and for every Hermitian family C the sum over i,j of Re Tr(Cⱼ P(AⱼAᵢ) Cᵢ) is at least −∑‖Cᵢ‖²/r.
-/

open scoped Matrix
open Matrix Finset QOvoid
namespace FlatLines
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable {χ : AddChar F ℂ} {t : F} {r m : ℕ}

def sp (p q : Label F) := QOvoid.dot p.1 q.2 + QOvoid.dot q.1 p.2
def valid (χ : AddChar F ℂ) (t : F) (p : Label F) := good χ t p.1 p.2

omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma sp_symm (p q : Label F) : sp p q = sp q p := add_comm _ _
omit [Fintype F] [DecidableEq F] in
lemma sp_self (p : Label F) : sp p p = 0 := CharTwo.add_self_eq_zero _
omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma sp_mul (p q : Label F) (a : F) : sp p (a • q) = a * sp p q := by
  simp [sp,QOvoid.dot]
  ring
omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma sp_sum (p q w : Label F) : sp p (q+w) = sp p q + sp p w := by
  simp [sp,QOvoid.dot]
  ring
omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma scale_valid {p : Label F} (hp : valid χ t p) (a : F) : valid χ t (a • p) := by
  intro z
  convert hp (z*a) using 2
  simp [arg,phase,QOvoid.dot,QOvoid.move]
  ring

lemma together (ht : χ t = -1) {p q : Label F} (hp : valid χ t p)
    (hq : valid χ t q) : valid χ t (p+q) ↔ sp p q = 0 := by
  have e (z : F) : χ (arg t z (p+q).1 (p+q).2) = χ (z^2 * sp p q) := by
    have u : arg t z (p+q).1 (p+q).2 =
        arg t z p.1 p.2 + arg t z q.1 q.2 + z^2 * sp p q := by
      simp only [arg,phase,QOvoid.move,sp,QOvoid.dot,Prod.fst_add,Prod.snd_add,mul_pow,CharTwo.add_sq]
      ring
    rw [u,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hp z,hq z,one_mul,one_mul]
  constructor
  · intro h
    by_contra hn
    have sur : Function.Surjective (fun z : F => z^2) := by
      apply Finite.surjective_of_injective
      intro x y hxy
      have h0 : (x+y)^2=0 := by rw [CharTwo.add_sq,show x^2=y^2 from hxy,CharTwo.add_self_eq_zero]
      have h1 := sq_eq_zero_iff.mp h0
      calc
        x = x+(y+y) := by rw [CharTwo.add_self_eq_zero,add_zero]
        _ = y := by rw [← add_assoc,h1,zero_add]
    obtain ⟨z,hz⟩ := sur (t/sp p q)
    have w := e z
    rw [h z,show z^2 = _ from hz,div_mul_cancel₀ _ hn,ht] at w
    norm_num at w
  · intro h z
    rw [e,h,mul_zero,AddChar.map_zero_eq_one]

lemma pole (ht : χ t = -1) {p : Label F} (hp : valid χ t p)
    (h : p.1.1 = 0) : p.1.2 = 0 ∧ p.2.2 = 0 := by
  have h1 : p.1.2 = 0 := by
    by_contra hn
    have e : arg t p.1.2⁻¹ p.1 p.2 = t := by
      have e1 : (p.1.2^2)⁻¹ * p.1.2 = p.1.2⁻¹ := by field_simp
      simp [arg,phase,QOvoid.dot,QOvoid.move,h,inv_mul_cancel₀ hn,e1,CharTwo.add_self_eq_zero]
    have u := hp p.1.2⁻¹
    rw [e,ht] at u
    norm_num at u
  refine ⟨h1,?_⟩
  by_contra hn
  have e : arg t (t/p.2.2) p.1 p.2 = t := by
    simp [arg,phase,QOvoid.dot,QOvoid.move,h,h1,div_mul_cancel₀ _ hn]
  have u := hp (t/p.2.2)
  rw [e,ht] at u
  norm_num at u

lemma on_line (ht : χ t = -1) {p q : Label F} (hp : valid χ t p)
    (hq : valid χ t q) (hne : p ≠ 0) (hs : sp p q = 0) : ∃ a : F, q = a • p := by
  by_cases h : p.1.1 = 0
  · obtain ⟨h1,h2⟩ := pole ht hp h
    have hb : p.2.1 ≠ 0 := by
      intro he
      exact hne (Prod.ext (Prod.ext h h1) (Prod.ext he h2))
    have hq0 : q.1.1 = 0 := by simpa [sp,QOvoid.dot,h,h1,h2,hb] using hs
    obtain ⟨h3,h4⟩ := pole ht hq hq0
    refine ⟨q.2.1/p.2.1,Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩ <;>
      simp [h,h1,h2,hq0,h3,h4,div_mul_cancel₀ _ hb]
  let a := q.1.1/p.1.1
  let w := q + a • p
  have hw : valid χ t w := (together ht hq (scale_valid hp a)).mpr (by
    rw [sp_mul,sp_symm,hs,mul_zero])
  have hw0 : w.1.1 = 0 := by simp [w,a,div_mul_cancel₀ _ h,CharTwo.add_self_eq_zero]
  obtain ⟨h1,h2⟩ := pole ht hw hw0
  have e : sp p w = 0 := by rw [show w = q + a • p from rfl,sp_sum,sp_mul,sp_self,hs]; simp
  have hw1 : w.2.1 = 0 := by simpa [sp,QOvoid.dot,hw0,h1,h2,h] using e
  have hwz : w = 0 := Prod.ext (Prod.ext hw0 h1) (Prod.ext hw1 h2)
  refine ⟨a,?_⟩
  calc
    q = q + (a • p + a • p) := by rw [CharTwo.add_self_eq_zero,add_zero]
    _ = a • p := by rw [← add_assoc,show q + a • p = 0 from hwz,zero_add]

def ray (p : Label F) := Set.range (fun a : F => a • p)

lemma same_ray (ht : χ t = -1) {p q : Label F} (hp : valid χ t p)
    (hq : valid χ t q) (hne : p ≠ 0) (hqe : q ≠ 0) :
    valid χ t (p+q) ↔ ray p = ray q := by
  rw [together ht hp hq]
  constructor
  · intro hs
    obtain ⟨a,ha⟩ := on_line ht hp hq hne hs
    obtain ⟨b,hb⟩ := on_line ht hq hp hqe ((sp_symm q p).trans hs)
    apply Set.Subset.antisymm
    · rintro _ ⟨c,rfl⟩
      exact ⟨c*b,by simp only [hb,mul_smul]⟩
    · rintro _ ⟨c,rfl⟩
      exact ⟨c*a,by simp only [ha,mul_smul]⟩
  intro hr
  have hmem : q ∈ ray p := by rw [hr]; exact ⟨1,one_smul _ _⟩
  obtain ⟨a,rfl⟩ := hmem
  rw [sp_mul,sp_self,mul_zero]

open FlatMissing QUniform FlatAction

lemma basis_prod (χ : AddChar F ℂ) (e : Fin r ≃ V F) (p q : Label F) :
    ∃ s : ℂ, basis χ e p * basis χ e q = s • basis χ e (p+q) := by
  let a := phaseRoot χ p * phaseRoot χ q * χ (dot p.1 q.2) / phaseRoot χ (p+q)
  refine ⟨(Fintype.card F:ℂ)⁻¹ * a,?_⟩
  simp only [basis,Matrix.smul_mul,Matrix.mul_smul,Matrix.submatrix_mul_equiv,
    FlatMissing.product,smul_smul,a]
  ext i j : 1
  simp only [submatrix_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma basis_diag (hχ : χ.IsPrimitive) (e : Fin r ≃ V F) (p : Label F) :
    basis χ e p * basis χ e p = ((↑(1/(r:ℝ))):ℂ) • (1:Mat r) := by
  obtain ⟨s,hs⟩ := basis_prod χ e p p
  have e0 : p+p=0 := Prod.ext (twice _) (twice _)
  have bz : basis χ e (0 : Label F) = (Fintype.card F:ℂ)⁻¹ • (1:Mat r) := by
    rw [basis,W_zero]
    ext i j
    simp [Matrix.one_apply]
  rw [e0,bz,smul_smul] at hs
  have he := gram χ hχ e p p
  rw [hs,if_pos rfl,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at he
  have hr : (r:ℂ) ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact zero_ne_one he
  rw [hs,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,← (eq_div_iff hr).mpr he]

lemma basis_comm (χ : AddChar F ℂ) (e : Fin r ≃ V F) {p q : Label F} (h : sp p q = 0) :
    basis χ e p * basis χ e q = basis χ e q * basis χ e p := by
  have hh : dot p.1 q.2 = dot q.1 p.2 := by
    calc
      _ = dot p.1 q.2 + (dot q.1 p.2 + dot q.1 p.2) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = _ := by rw [← add_assoc,show dot p.1 q.2 + dot q.1 p.2 = 0 from h,zero_add]
  simp only [basis,Matrix.smul_mul,Matrix.mul_smul,Matrix.submatrix_mul_equiv,
    FlatMissing.product,hh,add_comm q p,mul_comm (phaseRoot χ q) (phaseRoot χ p)]

lemma selected (d : Fin m ≃ ↥((domain χ t).erase 0)) (i) :
    valid χ t (d i).val := (mem_domain χ t _ _).mp (mem_erase.mp (d i).property).2

lemma proj_basis (hχ : χ.IsPrimitive) (e : Fin r ≃ V F)
    (d : Fin m ≃ ↥((domain χ t).erase 0)) (p : Label F) :
    let A := fun i => basis χ e (d i)
    (valid χ t p → p ≠ 0 → part A (basis χ e p) = basis χ e p) ∧
    (¬valid χ t p → part A (basis χ e p) = 0) := by
  intro A
  constructor
  · intro hp hn
    let s : ↥((domain χ t).erase 0) := ⟨p,mem_erase.mpr ⟨hn,(mem_domain χ t _ _).mpr hp⟩⟩
    have he (i) : (d i).val = p ↔ i = d.symm s := by
      change (d i).val = s.val ↔ _
      rw [Subtype.val_inj,Equiv.eq_symm_apply]
    simp [part,A,gram χ hχ,he,ite_smul,s]
  · intro hp
    have ne (i) : (d i).val ≠ p := by
      intro h
      apply hp
      rw [← h]
      exact selected d i
    simp [part,A,gram χ hχ,ne]

open scoped Classical in
lemma classes (hχ : χ.IsPrimitive) (ht : χ t = -1) (e : Fin r ≃ V F)
    (d : Fin m ≃ ↥((domain χ t).erase 0)) :
    let A := fun i => basis χ e (d i)
    ∀ i j, (part A (A i * A j) = part A (A j * A i)) ∧
      part A (A i * A j) + (if i=j then ((↑(1/(r:ℝ))):ℂ) • (1:Mat r) else 0) =
        if ray (d i).val = ray (d j).val then A i * A j else 0 := by
  classical
  intro A i j
  have hpi := selected d i
  have hpj := selected d j
  have hi := (mem_erase.mp (d i).property).1
  have hj := (mem_erase.mp (d j).property).1
  have rel := same_ray ht hpi hpj hi hj
  by_cases hij : i = j
  · subst j
    have hd : A i * A i = ((↑(1/(r:ℝ))):ℂ) • (1:Mat r) := basis_diag hχ e _
    have ht1 : part A (1:Mat r) = 0 := by
      have htA : ∀ i, (A i).trace = 0 := (QOvoid.family χ hχ t ht e d).2.2.1
      simp [part,htA]
    rw [hd,part_scale,ht1,smul_zero,zero_add,if_pos rfl,if_pos rfl]
    exact ⟨rfl,rfl⟩
  rw [if_neg hij,add_zero]
  have hz : (d i).val+(d j).val ≠ 0 := by
    intro eq
    have h1 : (d i).val = (d j).val := by
      calc
        _ = (d i).val + ((d j).val + (d j).val) := by
          rw [show (d j).val + (d j).val = 0 from Prod.ext (twice _) (twice _),add_zero]
        _ = _ := by rw [← add_assoc,eq,zero_add]
    exact hij (d.injective (Subtype.ext h1))
  obtain ⟨a,ha⟩ := basis_prod χ e (d i) (d j)
  change A i * A j = _ at ha
  by_cases h : valid χ t ((d i).val + (d j).val)
  · have he : A i * A j = A j * A i := basis_comm χ e ((together ht hpi hpj).mp h)
    rw [if_pos (rel.mp h),← he,ha,part_scale]
    have hp := (proj_basis hχ e d _).1 h hz
    rw [hp]
    exact ⟨rfl,rfl⟩
  · obtain ⟨b,hb⟩ := basis_prod χ e (d j) (d i)
    change A j * A i = _ at hb
    rw [add_comm (d j).val] at hb
    rw [if_neg (mt rel.mpr h),ha,hb,part_scale,part_scale,(proj_basis hχ e d _).2 h,
        smul_zero,smul_zero]
    exact ⟨rfl,rfl⟩

end
end FlatLines

open scoped Classical Matrix in
theorem flat_transverse_ovoid_products {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1)
    {r m : ℕ} (e : Fin r ≃ QOvoid.V F) (d : Fin m ≃ ↥((QOvoid.domain χ t).erase 0)) :
    let A := fun i => QOvoid.basis χ e (d i)
    (∀ i j, QUniform.part A (A i * A j) = QUniform.part A (A j * A i)) ∧
    ∀ C : QUniform.Fam r m, (∀ i, (C i).IsHermitian) →
      0 ≤ FlatResidual.dotR C (FlatResidual.block A C) + (1/(r:ℝ))*FlatResidual.cost C := by
  intro A
  have h := FlatLines.classes hχ ht e d
  have ha : ∀ i, (A i).IsHermitian := (QOvoid.family χ hχ t ht e d).2.1
  exact ⟨fun i j => (h i j).1,flat_transverse_group_positive
    (fun i => FlatLines.ray (d i).val) ha (fun i j => (h i j).2)⟩
