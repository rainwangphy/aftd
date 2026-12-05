import AFTD.Prelude
import AFTD.Kb.Tcs.SixMomentPositivePartUpper

/-!
# six_moment_positive_part_four_atom_attainment

Topic: online_algorithms   Node: 43fa95991537

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

A symmetric four-atom law attains the positive-part upper bound for Gaussian moments through degree seven. Its two radii are sqrt(3±sqrt(6)).
-/

open Finset

theorem six_moment_positive_part_four_atom_attainment :
    ∃ a b w : ℝ, 0≤ a ∧ 0≤ b ∧ w ∈ Set.Ioo 0 1 ∧
      w*a^2+(1-w)*b^2=1 ∧ w*a^4+(1-w)*b^4=3 ∧ w*a^6+(1-w)*b^6=15 ∧
      (w*a+(1-w)*b)/2=(1+Real.sqrt 3)/(2*Real.sqrt (6+2*Real.sqrt 3)) := by
  let j := Real.sqrt 6
  let p := Real.sqrt 3
  let s := Real.sqrt (6+2*p)
  let a := Real.sqrt (3-j)
  let b := Real.sqrt (3+j)
  let w := 1/2+j/6
  have jn : 0≤ j := Real.sqrt_nonneg _
  have J : j^2=6 := Real.sq_sqrt (by norm_num)
  have jlt : j<3 := by nlinarith only [J,sq_nonneg (j-3)]
  have pn : 0≤ p := Real.sqrt_nonneg _
  have P : p^2=3 := Real.sq_sqrt (by norm_num)
  have ss : 0<s := by dsimp only [s]; positivity
  have S : s^2=6+2*p := Real.sq_sqrt (by positivity)
  have an : 0≤ a := Real.sqrt_nonneg _
  have bn : 0≤ b := Real.sqrt_nonneg _
  have A : a^2=3-j := Real.sq_sqrt (by linarith only [jlt])
  have B : b^2=3+j := Real.sq_sqrt (by positivity)
  have W : w ∈ Set.Ioo 0 1 := by dsimp only [w,Set.mem_Ioo]; constructor <;> linarith only [jn,jlt]
  have AB : a*b=p := by
    apply (sq_eq_sq₀ (mul_nonneg an bn) pn).mp
    rw [mul_pow,A,B,P]; nlinarith only [J]
  have plus : a+b=s := by
    apply (sq_eq_sq₀ (add_nonneg an bn) ss.le).mp
    linarith only [A,B,AB,S]
  have m₂ : w*a^2+(1-w)*b^2=1 := by
    rw [A,B]; dsimp only [w]; linarith only [J]
  have a₄ : a^4=6*a^2-3 := by rw [show a^4=(a^2)^2 by ring,A]; nlinarith only [J]
  have b₄ : b^4=6*b^2-3 := by rw [show b^4=(b^2)^2 by ring,B]; nlinarith only [J]
  have m₄ : w*a^4+(1-w)*b^4=3 := by
    rw [a₄,b₄]; linear_combination 6*m₂
  have a₆ : a^6=6*a^4-3*a^2 := by linear_combination a^2*a₄
  have b₆ : b^6=6*b^4-3*b^2 := by linear_combination b^2*b₄
  have m₆ : w*a^6+(1-w)*b^6=15 := by
    rw [a₆,b₆]; linear_combination 6*m₄-3*m₂
  refine ⟨a,b,w,an,bn,W,m₂,m₄,m₆,?_⟩
  change _=(1+p)/(2*s)
  apply (eq_div_iff (show 2*s≠0 by positivity)).mpr
  rw [← plus]
  linear_combination m₂+AB
