import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatObservableSignedDivisibility
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle

/-!
# flat_transverse_signed_split

Topic: quantum   Node: f8d4880f2b74

Provenance: helper lemma. Helper for OP-4076 on flat observables. Uses the channel identities of OP-3544 and triple trace energy from OP-4066.

Let A,B satisfy the flat transverse hypotheses at c>0 with dimension r≥2, cr>1 and (cr+1)²=r. Assume each probe pair commutes or anticommutes. There are a Hermitian traceless X and a Hermitian family C with ∑ᵢ AᵢCᵢ=0 for which Bᵢ−Cᵢ=AᵢX+XAᵢ−(2/r)Tr(AᵢX)I. The squared norm of B splits as the squared norm of C plus 2(c(r+2)−1−2/r) times the squared norm of PX plus 2c(r+2) times the squared norm of X−PX, where P projects onto the probe span. The response form splits as the form on C plus the squared norm of PC minus (4/r)(c(r+2)−1−2/r) times the squared norm of PX. The form on C is at least (3/5−9c/2−5(rc²+3c−1)/4) times its squared norm.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual
namespace TransSigned
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

lemma five (B C : Fam r m) (hc : ∀ i, (C i).IsHermitian) :
    0 ≤ 4 * FlatResidual.cost C + 20 * dotR C B + 25 * FlatResidual.cost B := by
  simp only [FlatResidual.cost,dotR,Finset.mul_sum,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  have h := ep ((2:ℂ) • C i + (5:ℂ) • B i)
  have e : ((B i)ᴴ * C i).trace.re = (C i * B i).trace.re := by
    have h' := trace_conjTranspose (C i * B i)
    rw [conjTranspose_mul,(hc i).eq] at h'
    simp [h']
  simp only [energy,conjTranspose_add,conjTranspose_smul,(hc i).eq,star_ofNat,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,e] at h ⊢
  norm_num at h
  linarith

def slope (c r : ℝ) := 3/5-9/2*c-5/4*(r*c^2+3*c-1)

lemma centered (hr : 2 ≤ r) (hp : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (h : flat A c) (hc : ∀ i, (C i).IsHermitian)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hz : contract A C = 0) :
    slope c r * FlatResidual.cost C ≤ form A C c := by
  have hsq := five (act A C) C hc
  have hpos := flat_transverse_signed_triangle hr hp h ha ht hg hb hc
  have eq : FlatResidual.cost (FlatResidual.act A C) =
      c * FlatResidual.cost C - FlatResidual.dotR C (FlatResidual.block A C) := by
    rw [FlatResidual.act_cost ha hc, FlatResidual.cost_eq hc]
    simp only [FlatResidual.dotR,FlatResidual.act_square h hg hz,Matrix.mul_sub,
      Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      sum_sub_distrib,Finset.mul_sum]
  rw [eq] at hsq
  unfold form slope
  linarith only [hsq,hpos]

lemma jac_dot (ha : ∀ i, (A i).IsHermitian)
    (hb : ∀ i, (B i).IsHermitian) (hb0 : ∀ i, (B i).trace = 0)
    (hx : X.IsHermitian) (g : ℝ) :
    dotR B (jac A X g) = 2*(contract A B * X).trace.re := by
  have row (i) : (B i * (A i * X)).trace.re = (A i * B i * X).trace.re := by
    have e := rev (B i) (A i * X) (hb i)
    rw [conjTranspose_mul,hx.eq,(ha i).eq,← Matrix.mul_assoc,trace_mul_comm _ (A i),
      ← Matrix.mul_assoc] at e
    exact e.symm
  have row' (i) : (B i * (X * A i)).trace.re = (A i * B i * X).trace.re := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ (A i),Matrix.mul_assoc]
  simp only [dotR,jac,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    trace_add,trace_sub,trace_smul,hb0,smul_zero,sub_zero,Complex.add_re,row,row',
    contract,Matrix.sum_mul,trace_sum,Complex.re_sum,sum_add_distrib,two_mul]

lemma pyth (h : flat A c) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (ha : ∀ i, (A i).IsHermitian)
    (hb : ∀ i, (B i).IsHermitian)
    (hc : ∀ i, (C i).IsHermitian) (hc0 : ∀ i, (C i).trace = 0)
    (hx : X.IsHermitian) (hx0 : X.trace = 0) {g : ℝ} (gg : g*r=2)
    (hj : B-C = jac A X g) (hz : contract A C = 0) :
    FlatResidual.cost B = FlatResidual.cost C +
      2*(c*((r:ℝ)+2) - (1+g)) * energy (part A X) +
      2*(c*((r:ℝ)+2)) * energy (X - part A X) := by
  have hcj := jac_dot ha hc hc0 hx g
  rw [hz,Matrix.zero_mul,trace_zero,Complex.zero_re,mul_zero,← hj,dot_sub_r] at hcj
  have hjj := jac_dot ha (jac_star ha hx g) (jac_trace gg) hx g
  have e := project ha hg X
  rw [hx.eq,trace_mul_comm] at e
  have eq : (contract A (jac A X g) * X).trace.re =
      c*((r:ℝ)+2)*energy X - (1+g)*energy (part A X) := by
    rw [jac_contract h ht hx0,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,trace_sub,
      trace_smul,trace_smul,e]
    simp [energy,hx.eq,Complex.mul_re,Complex.mul_im]
  rw [eq,← hj,dot_sub_l,dot_sub_r,dot_sub_r,dot_comm B C] at hjj
  rw [projnorm ha hg,cost_eq hb,cost_eq hc]
  linarith only [hcj,hjj]


end
end TransSigned
open TransSigned

theorem flat_transverse_signed_split {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hp : 0 < c) (htc : 1 < c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    ∃ (X : Mat r) (C : Fam r m), X.IsHermitian ∧ X.trace = 0 ∧
      (∀ i, (C i).IsHermitian) ∧ contract A C = 0 ∧ B-C = jac A X (2/r) ∧
      FlatResidual.cost B = FlatResidual.cost C +
        2*(c*((r:ℝ)+2) - (1+2/r)) * energy (part A X) +
        2*(c*((r:ℝ)+2)) * energy (X - part A X) ∧
      form A B c = form A C c + FlatResidual.cost (proj A C) -
        2*(2/(r:ℝ))*((c*((r:ℝ)+2)-(1+2/r))*energy (part A X)) ∧
      slope c r * FlatResidual.cost C ≤ form A C c := by
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,hcom⟩ := hab
  have h : flat A c := by intro x; simpa only [QUniform.f,Matrix.mul_one] using hf x
  have hhr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨hd,he,_,_⟩ := FlatResidual.params hhr htc hsq
  have hz : (contract A B).IsHermitian := by
    rw [sum_sub_distrib,sub_eq_zero] at hcom
    exact (contract_star ha hb).trans hcom.symm
  have hz0 : (contract A B).trace = 0 := by simp [contract,trace_sum,ho]
  let g : ℝ := 2/(r:ℝ)
  have gg : g*r = 2 := div_mul_cancel₀ _ hhr.ne'
  obtain ⟨X,hx,hx0,hj⟩ := split_exists h ht ha hg _ hz hz0 g hd he
  let C := B - jac A X g
  have hh : B-C = jac A X g := by unfold C; abel
  have hc (i) : (C i).IsHermitian := (hb i).sub (jac_star ha hx g i)
  have hc0 (i) : (C i).trace = 0 := by
    rw [show C i = B i - jac A X g i from rfl,trace_sub,hb0,jac_trace gg,sub_zero]
  have hct : contract A C = 0 := by
    unfold C contract
    simp only [Pi.sub_apply,Matrix.mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr hj.symm
  refine ⟨X,C,hx,hx0,hc,hct,hh,pyth h ht hg ha hb hc hc0 hx hx0 gg hh hct,?_,
    centered hr hp ha ht hg h hc hs hct⟩
  have hgap := gap h ht hg ha hx g hb hb0 hc hc0 ho hh hct
  rw [adjust h ht hg ha hx hx0 g hj.symm] at hgap
  exact hgap
