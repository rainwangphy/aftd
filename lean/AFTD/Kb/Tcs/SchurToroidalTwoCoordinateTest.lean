import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# schur_toroidal_two_coordinate_test

Topic: quantum   Node: 25a93170f7a0

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

There are two normalized linear tests on an anchored pair of unit complex coordinates that leave just finitely many pairs. The constant, the two coordinates and their conjugates are linearly independent over the complex numbers on that finite set.
-/

open Complex
open scoped ComplexConjugate
set_option maxHeartbeats 2200000
namespace SC2303

theorem phase (z : ℂ) : ‖z‖ = 1 ↔ z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,Complex.ofReal_inj]
  constructor
  · intro e; rw [e]; norm_num
  · intro e; nlinarith [norm_nonneg z]

theorem third : ∃ w : ℂ, 1 + w + conj w = 0 ∧ w * conj w = 1 ∧ w ≠ conj w := by
  let t : ℝ := Real.sqrt 3
  have ht : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have tp : 0 < t := by unfold t; positivity
  refine ⟨⟨-1/2,t/2⟩,?_,?_,?_⟩
  · apply Complex.ext <;> simp <;> ring
  · rw [Complex.mul_conj,Complex.normSq_apply]
    simp only [← Complex.ofReal_one,Complex.ofReal_inj]
    nlinarith
  · intro e
    have h := congrArg Complex.im e
    simp at h
    linarith

theorem scale (d : ℕ) (hd : 0 < d) :
    ∃ k : ℂ, ∀ z : ℂ, ‖k*z‖ = 1 ↔ z * conj z = (d : ℂ) := by
  let c : ℂ := (Real.sqrt (d:ℝ):ℂ)
  have h : c * conj c = d := by
    unfold c
    rw [Complex.conj_ofReal,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    simp
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < (d:ℝ))).ne'
  have hcn : conj c ≠ 0 := by simpa using hn
  refine ⟨c⁻¹,fun z => ?_⟩
  rw [phase,map_mul,map_inv₀,← h]
  constructor
  · intro e
    field_simp at e
    linear_combination e
  · intro e
    field_simp
    linear_combination e

def corr (x y : ℂ) := x + conj x*y + conj y

theorem cubed (x y : ℂ) (hx : x * conj x = 1) (h : corr x y = 0) : x^3 = 1 := by
  have c := congrArg (fun z => conj z) h
  simp only [corr,map_add,map_mul,starRingEnd_self_apply,map_zero] at c
  unfold corr at h
  linear_combination x^2 * h - x*c - (x*y-1)*hx

theorem test (w x y : ℂ) (hw : 1+w+conj w = 0) (wp : w*conj w = 1) (ne : w ≠ conj w)
    (hx : x*conj x = 1) (hy : y*conj y = 1) :
    ((1+x+y)*conj (1+x+y) = 3 ∧ (1+w*x+conj w*y)*conj (1+w*x+conj w*y) = 3) ↔
    corr x y = 0 := by
  have a : (1+x+y)*conj (1+x+y)-3 = corr x y + conj (corr x y) := by
    simp only [corr,map_add,map_one,map_mul,starRingEnd_self_apply]
    linear_combination hx + hy
  have ws : w^2 = conj w := by linear_combination (w-1)*hw - wp
  have wc : (conj w)^2 = w := by linear_combination (conj w-1)*hw - wp
  have b : (1+w*x+conj w*y)*conj (1+w*x+conj w*y)-3 =
      w*corr x y + conj w * conj (corr x y) := by
    simp only [corr,map_add,map_one,map_mul,starRingEnd_self_apply]
    linear_combination (x*conj x+y*conj y)*wp + hx + hy + x*conj y*ws + conj x*y*wc
  rw [← sub_eq_zero,← sub_eq_zero (a := (1+w*x+conj w*y)*conj (1+w*x+conj w*y)),a,b]
  constructor
  · rintro ⟨e,f⟩
    apply (mul_eq_zero.mp (show (w-conj w)*corr x y = 0 by linear_combination f - conj w*e)).resolve_left
    exact sub_ne_zero.mpr ne
  · intro e; simp [e]

theorem root_three {w z : ℂ} (hw : 1+w+conj w=0) (wp : w*conj w=1)
    (hz : z^3=1) : z ∈ ({1,w,conj w} : Set ℂ) := by
  have h : (z-1)*(z-w)*(z-conj w) = 0 := by
    linear_combination hz - z*(z-1)*hw + (z-1)*wp
  simpa only [mul_eq_zero,sub_eq_zero,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc] using h

end SC2303

open SC2303 in

theorem schur_toroidal_two_coordinate_test :
    ∃ a b c : ℂ,
      let P := fun x y : ℂ => ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖a*(1+x+y)‖ = 1 ∧ ‖a*(1+b*x+c*y)‖ = 1
      {p : ℂ × ℂ | P p.1 p.2}.Finite ∧
      ∀ A B C D E : ℂ, (∀ x y, P x y →
        A + B*x + C*conj x + D*y + E*conj y = 0) →
        A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 := by
  obtain ⟨w,hw,wp,ne⟩ := third
  obtain ⟨k,hk⟩ := scale 3 (by decide)
  refine ⟨k,w,conj w,?_⟩
  intro P
  have key (x y) : P x y ↔ x*conj x = 1 ∧ y*conj y = 1 ∧ corr x y = 0 := by
    unfold P
    rw [hk,hk,phase,phase]
    norm_num only [Nat.cast_ofNat]
    exact and_congr_right fun hx => and_congr_right fun hy => test w x y hw wp ne hx hy
  constructor
  · have fin : ({1,w,conj w} : Set ℂ).Finite := by simp
    apply (fin.prod fin).subset
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy⟩ := (key x y).mp h
    have hyx : corr y x = 0 := by
      have h := congrArg (fun z => conj z) hxy
      simp only [corr,map_add,map_mul,starRingEnd_self_apply,map_zero] at h
      unfold corr
      linear_combination h
    exact ⟨root_three hw wp (cubed x y hx hxy),root_three hw wp (cubed y x hy hyx)⟩
  intro A B C D E h
  have wc : conj w * w = 1 := by rw [mul_comm,wp]
  have h1 := h 1 w ((key _ _).mpr ⟨by simp,wp,by simpa [corr] using hw⟩)
  have h2 := h 1 (conj w) ((key _ _).mpr ⟨by simp,by simpa using wc,by
    simp [corr]; linear_combination hw⟩)
  have h3 := h w 1 ((key _ _).mpr ⟨wp,by simp,by simp [corr]; linear_combination hw⟩)
  have h4 := h (conj w) 1 ((key _ _).mpr ⟨by simpa using wc,by simp,by
    simp [corr]; linear_combination hw⟩)
  have h5 := h w w ((key _ _).mpr ⟨wp,wp,by unfold corr; linear_combination hw + wc⟩)
  simp only [map_one,mul_one,starRingEnd_self_apply] at h1 h2 h3 h4
  have de : D = E := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (w-conj w)*(D-E) = 0 by linear_combination h1-h2)).resolve_left (sub_ne_zero.mpr ne))
  have bc : B = C := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (w-conj w)*(B-C) = 0 by linear_combination h3-h4)).resolve_left (sub_ne_zero.mpr ne))
  subst C; subst E
  have b0 : B = 0 := by linear_combination (h1-h5+B*hw)/3
  have d0 : D = 0 := by linear_combination (h3-h5+D*hw)/3
  subst B; subst D
  simpa using h1
