import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseChordSeparation
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest
import AFTD.Kb.Tcs.G

/-!
# schur_phase_chord_range

Topic: quantum   Node: 87b09111b86f

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

The unit-modulus vectors in the range of the linear binary chord frame are exactly the chord words times their anchor phase.
-/

set_option maxHeartbeats 1800000
open Finset
open scoped ComplexConjugate
namespace SC4043
noncomputable section
variable {J : Type}
abbrev Input (J : Type) := Bool ⊕ J

def encode (u : J → ℂ) (z : Input J → ℂ) : Row J → ℂ
  | .inl _ => z (.inl false) + z (.inl true)
  | .inr (.inl false) => z (.inl false) - z (.inl true)
  | .inr (.inl true) => testB false * z (.inl false) + testB true * z (.inl true)
  | .inr (.inr (j,b)) => chord b false * (z (.inl false) + u j * z (.inl true)) +
      (8 * Complex.I / 5) * z (.inr j)

def frame (u : J → ℂ) : (Input J → ℂ) →ₗ[ℂ] (Row J → ℂ) where
  toFun := encode u
  map_add' a b := by
    funext i
    rcases i with x|(e|⟨j,d⟩)
    · simp [encode]; ring
    · cases e <;> simp [encode] <;> ring
    · simp [encode]; ring
  map_smul' a b := by
    funext i
    rcases i with x|(e|⟨j,d⟩)
    · simp [encode]; ring
    · cases e <;> simp [encode] <;> ring
    · simp [encode]; ring

lemma frame_inj (u : J → ℂ) : Function.Injective (frame u) := by
  intro a b he
  have e := congrFun he anchor
  have f := congrFun he ctrl
  change a (.inl false) + a (.inl true) = b (.inl false) + b (.inl true) at e
  change a (.inl false) - a (.inl true) = b (.inl false) - b (.inl true) at f
  have e0 : a (.inl false) = b (.inl false) := by linear_combination (e+f)/2
  have e1 : a (.inl true) = b (.inl true) := by linear_combination (e-f)/2
  funext i
  rcases i with d|j
  · cases d <;> assumption
  have g := congrFun he (slot j false)
  simp only [frame,LinearMap.coe_mk,AddHom.coe_mk,encode,slot,e0,e1,add_right_inj] at g
  exact mul_left_cancel₀ (by exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)) g

def code [DecidableEq J] (u : J → ℂ) (a : Label J) : Input J → ℂ
  | .inl b => if b=a.1 then 1 else 0
  | .inr j => if j ∈ a.2 then twist u a.1 j else 0

lemma code_eq [DecidableEq J] (u : J → ℂ) (a : Label J) :
    frame u (code u a) = word u a := by
  rcases a with ⟨b,S⟩
  funext i
  change encode u _ _ = _
  rcases i with x|(d|⟨j,d⟩)
  · cases b <;> simp [encode,word,code]
  · cases d <;> cases b <;> simp [encode,word,code,branch]
  · by_cases h : j ∈ S <;> cases b <;> cases d <;>
      simp [encode,word,code,twist,h,chord] <;> ring

lemma chord_unit (b d : Bool) : ‖chord b d‖ = 1 := by
  rw [SC2303.phase]
  cases b <;> cases d <;> apply Complex.ext <;> norm_num [chord,map_ofNat]

lemma word_unit [DecidableEq J] (u : J → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (a : Label J) (i : Row J) : ‖word u a i‖ = 1 := by
  rcases a with ⟨b,S⟩
  rcases i with x|(d|⟨j,d⟩)
  · simp [word]
  · rw [SC2303.phase]
    cases d <;> cases b <;> apply Complex.ext <;> norm_num [word,branch,testB,map_ofNat]
  · simp only [word,norm_mul,chord_unit,mul_one]
    cases b <;> simp [twist,hu]

lemma control_test (z : ℂ) (a : ‖z‖=1) (b : ‖(3+4*Complex.I*z)/5‖=1) :
    ∃ d, z = branch d := by
  have h := (SC2303.phase z).mp a
  rw [SC2303.phase] at b
  simp only [map_div₀,map_add,map_mul,map_ofNat,Complex.conj_I] at b
  have zz : (3+4*Complex.I*z)*(3-4*Complex.I*conj z) = 25 := by
    linear_combination 25*b
  have r : z = conj z := by
    apply mul_left_cancel₀ (show (12:ℂ) * Complex.I ≠ 0 from mul_ne_zero (by norm_num) Complex.I_ne_zero)
    linear_combination zz - 16*h + 16*z*conj z * Complex.I_sq
  have f : (z-1)*(z+1)=0 := by rw [← r] at h; linear_combination h
  rcases mul_eq_zero.mp f with e|e
  · exact ⟨false,sub_eq_zero.mp e⟩
  · exact ⟨true,eq_neg_of_add_eq_zero_left e⟩

lemma end_test (z : ℂ) (a : ‖z‖=1) (b : ‖z+6/5‖=1) : ∃ d, z = chord false d := by
  rw [SC2303.phase] at a b
  simp only [map_div₀,map_add,map_ofNat] at b
  have p : (z-chord false true)*(z-chord false false)=0 := by
    simp only [chord,if_true,Bool.false_eq_true,if_false]
    linear_combination 5/6*z*(b-a) - a - 16/25*Complex.I_sq
  rcases mul_eq_zero.mp p with e|e
  · exact ⟨true,sub_eq_zero.mp e⟩
  · exact ⟨false,sub_eq_zero.mp e⟩

lemma normalized [Fintype J] [DecidableEq J] (u : J → ℂ) (hu : ∀ j, ‖u j‖=1)
    (a : Input J → ℂ) (ha : ∀ i, ‖frame u a i‖=1) (ho : frame u a anchor=1) :
    ∃ d, frame u a = word u d := by
  change a (.inl false) + a (.inl true) = 1 at ho
  have ht : frame u a checkB = (3+4*Complex.I*frame u a ctrl)/5 := by
    simp only [frame,LinearMap.coe_mk,AddHom.coe_mk,checkB,ctrl,encode,testB,branch,
      Bool.false_eq_true,if_false,if_true]
    linear_combination 3/5*ho
  obtain ⟨b,hb⟩ := control_test _ (ha ctrl) (ht ▸ ha checkB)
  have eq (j) : frame u a (slot j true) = frame u a (slot j false) + 6/5 * twist u b j := by
    change a (.inl false) - a (.inl true) = branch b at hb
    simp only [frame,LinearMap.coe_mk,AddHom.coe_mk,slot,encode,chord,Bool.false_eq_true,if_false,if_true]
    cases b <;> norm_num [branch,twist] at hb ⊢ <;>
      linear_combination 3/5*(1+u j)*ho + 3/5*(1-u j)*hb
  have chooseBit (j : J) : ∃ d, frame u a (slot j false) = twist u b j * chord false d := by
    have n : ‖twist u b j‖=1 := by cases b <;> simp [twist,hu]
    have nn := tw_ne u hu b j
    obtain ⟨d,hd⟩ := end_test (frame u a (slot j false)/twist u b j)
      (by rw [norm_div,ha,n,div_one]) (by
        rw [show frame u a (slot j false) / twist u b j + 6 / 5 =
            frame u a (slot j true) / twist u b j by rw [eq]; field_simp,
            norm_div,ha,n,div_one])
    exact ⟨d,by rw [mul_comm]; exact (div_eq_iff nn).mp hd⟩
  choose f hf using chooseBit
  classical
  let S := univ.filter (fun j => f j = true)
  refine ⟨(b,S),?_⟩
  funext i
  rcases i with x|(d|⟨j,d⟩)
  · exact ho
  · cases d
    · exact hb
    · rw [show (Sum.inr (Sum.inl true) : Row J)=checkB from rfl,ht,hb]; rfl
  have ed : decide (j ∈ S) = f j := by simp [S]
  change frame u a (slot j d) = twist u b j * chord d (decide (j ∈ S))
  rw [ed]
  cases d
  · exact hf j
  · rw [eq,hf]
    cases f j <;> norm_num [chord,map_ofNat] <;> ring
end
end SC4043
open SC4043

theorem schur_phase_chord_range {J : Type} [Fintype J] [DecidableEq J] (u : J → ℂ)
    (hu : ∀ j, ‖u j‖=1) (v : Row J → ℂ) (hv : ∀ i, ‖v i‖=1) :
    v ∈ LinearMap.range (frame u) ↔ ∃ d, ∀ i, v i = v anchor * word u d i := by
  have hn : v anchor ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (LinearMap.range (frame u)).smul_mem (v anchor)⁻¹ h
    obtain ⟨d,hd⟩ := normalized u hu a (by intro i; rw [ha]; simp [norm_mul,hv])
      (by rw [ha]; simp [hn])
    refine ⟨d, fun i => ?_⟩
    rw [← hd,ha,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hn]
  · rintro ⟨d,hd⟩
    exact ⟨v anchor • code u d,by rw [map_smul,code_eq];exact (funext hd).symm⟩
