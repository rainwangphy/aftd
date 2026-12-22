import AFTD.Prelude
import AFTD.Kb.Tcs.M

/-!
# binary_lift_adjugate_corner

Topic: elementary_number_theory   Node: da06bfbc6c3e

Provenance: helper lemma. Part of the moment reduction for stern_shifted_hankel_pair_base_distribution, OP-3911. The shift-one determinants are from arXiv:2612.26228, Section 5.1. Experiments 73251 and 73257.

Let M be a symmetric integral matrix with odd determinant D and characteristic vector c modulo two. Given Mw=e+2r and Mp=f+2s with eᵀw=0, put U=2cᵀ(Mw−e)−wᵀMw, V=2fᵀp−pᵀMp, W=eᵀp+fᵀw−wᵀMp. For J=adj(M), modulo eight one has eᵀJe=DU and (eᵀJe)(fᵀJf)−(eᵀJf)²=D²(UV−W²).
-/

namespace DiatomicCornerLift
open Matrix
set_option maxHeartbeats 1600000
variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}

lemma exchange (hs : M.IsSymm) (x y : Fin n → ℤ) :
    dotProduct (M *ᵥ x) y = dotProduct x (M *ᵥ y) := by
  have e := dotProduct_transpose_mulVec M x y
  rw [show Mᵀ = M from hs] at e
  rw [e,dotProduct_comm]

lemma expand (hs : M.IsSymm) (e f w p r s : Fin n → ℤ)
    (hr : M *ᵥ w = e + (2:ℤ) • r) (ht : M *ᵥ p = f + (2:ℤ) • s) :
    dotProduct e (M.adjugate *ᵥ f) =
      M.det * (dotProduct e p + dotProduct f w - dotProduct w (M *ᵥ p)) +
        4 * dotProduct r (M.adjugate *ᵥ s) := by
  have a : M.adjugate *ᵥ (M *ᵥ p) = M.det • p := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have b : dotProduct (M *ᵥ w) (M.adjugate *ᵥ s) = M.det * dotProduct w s := by
    rw [exchange hs,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  rw [show e = M *ᵥ w - (2:ℤ) • r by rw [hr,add_sub_cancel_right],
      show f = M *ᵥ p - (2:ℤ) • s by rw [ht,add_sub_cancel_right]]
  simp only [mulVec_sub,mulVec_smul,a,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,b]
  rw [dotProduct_comm (M *ᵥ p) w,dotProduct_comm s w]
  ring

lemma correct (ho : IsCoprime M.det 2) (c : Fin n → ℤ)
    (hc : ∀ z : Fin n → ℤ, (2:ℤ) ∣ dotProduct z (M *ᵥ z) - dotProduct c (M *ᵥ z))
    (r : Fin n → ℤ) :
    (2:ℤ) ∣ dotProduct r (M.adjugate *ᵥ r) - M.det * dotProduct c r := by
  have h := hc (M.adjugate *ᵥ r)
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm (M.adjugate *ᵥ r) r,←mul_sub] at h
  have t := ho.symm.dvd_of_dvd_mul_left h
  have odd : ¬(2:ℤ) ∣ M.det := by
    intro hd
    obtain ⟨a,b,hb⟩ := ho
    obtain ⟨j,ej⟩ := hd
    rw [ej] at hb
    have : (2:ℤ) ∣ 1 := ⟨a*j+b,by linear_combination -hb⟩
    norm_num at this
  have o : (2:ℤ) ∣ M.det-1 := by omega
  have u := dvd_mul_of_dvd_left o (dotProduct c r)
  rw [sub_mul,one_mul] at u
  omega

end DiatomicCornerLift

open Matrix DiatomicCornerLift in
theorem binary_lift_adjugate_corner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hs : M.IsSymm) (ho : IsCoprime M.det 2) (c e f w p r s : Fin n → ℤ)
    (hc : ∀ z : Fin n → ℤ, (2:ℤ) ∣ dotProduct z (M *ᵥ z) - dotProduct c (M *ᵥ z))
    (hr : M *ᵥ w = e + (2:ℤ) • r) (ht : M *ᵥ p = f + (2:ℤ) • s)
    (h0 : dotProduct e w = 0) :
    let a := dotProduct e (M.adjugate *ᵥ e)
    let b := dotProduct f (M.adjugate *ᵥ f)
    let g := dotProduct e (M.adjugate *ᵥ f)
    let U := 2 * dotProduct c (M *ᵥ w - e) - dotProduct w (M *ᵥ w)
    let V := 2 * dotProduct f p - dotProduct p (M *ᵥ p)
    let W := dotProduct e p + dotProduct f w - dotProduct w (M *ᵥ p)
    (8:ℤ) ∣ a - M.det * U ∧
    (8:ℤ) ∣ a*b - g^2 - M.det^2*(U*V-W^2) := by
  dsimp only
  have ee := DiatomicCornerLift.expand hs e e w w r r hr hr
  have ff := DiatomicCornerLift.expand hs f f p p s s ht ht
  have ef := DiatomicCornerLift.expand hs e f w p r s hr ht
  obtain ⟨k,hk⟩ := DiatomicCornerLift.correct ho c hc r
  let U := 2 * dotProduct c (M *ᵥ w - e) - dotProduct w (M *ᵥ w)
  let V := 2 * dotProduct f p - dotProduct p (M *ᵥ p)
  let W := dotProduct e p + dotProduct f w - dotProduct w (M *ᵥ p)
  have eq : dotProduct e (M.adjugate *ᵥ e) = M.det*U+8*k := by
    have d : dotProduct c (M *ᵥ w - e) = 2*dotProduct c r := by
      rw [hr,add_sub_cancel_left,dotProduct_smul,smul_eq_mul]
    unfold U
    rw [ee,d,h0]
    linear_combination 4*hk
  have ev : (2:ℤ) ∣ U := by
    unfold U
    rw [hr,dotProduct_add,dotProduct_comm w e,h0,dotProduct_smul,smul_eq_mul]
    omega
  obtain ⟨l,hl⟩ := ev
  refine ⟨⟨k,by rw [eq]; unfold U; ring⟩,?_⟩
  let m := dotProduct s (M.adjugate *ᵥ s)
  let t := dotProduct r (M.adjugate *ᵥ s)
  change (8:ℤ) ∣ _ - M.det^2 * (U*V-W^2)
  rw [eq,ff,ef,hl]
  refine ⟨k*(M.det*V+4*m) + M.det*l*m - M.det*W*t - 2*t^2,?_⟩
  unfold V W m t
  ring
