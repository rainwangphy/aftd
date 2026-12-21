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
import AFTD.Kb.Tcs.FlatTransverseSignedSplit

/-!
# flat_transverse_signed_rigidity

Topic: quantum   Node: 7308417cc817

Provenance: original. Related work: Related work: OP-4076, on arbitrary perturbations of flat observables. Theorem 2 of arXiv:2610.36076 treats constant purity of a selection of Pauli observables. The argument uses the channel, contraction and triple trace identities of OP-3544, OP-4066 and OP-4076.

Let r≥2, m be natural numbers, and let A,B be complex r by r matrix families indexed by Fin m satisfying flat_transverse_pair A B c with 7≤cr and (cr+1)²=r. Suppose each pair of A matrices commutes or anticommutes. Write E = flat_transverse_energy A B and N = ∑ᵢ Re Tr(BᵢBᵢ). Then (2c−2/r)N ≤ 4E. Equality holds if and only if there exists a traceless Hermitian r by r matrix X with ∑ᵢ Tr(AᵢX) Aᵢ = X and Bᵢ=AᵢX+XAᵢ−(2/r)Tr(AᵢX)I for all i.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual
namespace TransSigned
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

lemma coarse {r c : ℝ} (hr : 0 < r) (hn : 7 ≤ c*r) (hsq : (c*r+1)^2 = r) :
    0 < slope c r + 2/r := by
  apply pos_of_mul_pos_right _ hr.le
  have p : 0 ≤ (c*r-7)*(12*(c*r-7)+77) := by
    apply mul_nonneg <;> linarith
  unfold slope
  rw [mul_comm r,add_mul,div_mul_cancel₀ _ hr.ne']
  nlinarith only [hsq,p]

lemma jac_exact (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (h : flat A c)
    (hb : ∀ i, (B i).IsHermitian) (hb0 : ∀ i, (B i).trace = 0)
    (ho : ∀ i j, (A i * B j).trace = 0)
    (hx : X.IsHermitian) (hp : part A X = X) (g : ℝ)
    (hj : B = jac A X g) :
    form A B c + g*FlatResidual.cost B = 0 := by
  have he := jac_sum h ht hg ha hx g hb hb0
  have hd := jac_dot ha hb hb0 hx g
  rw [← hj, hp,show (fun i => part A (B i)) = 0 by funext i; simp [part,ho]] at he
  rw [← hj] at hd
  have hz : dotR B 0 = 0 := by simp [dotR]
  rw [hz] at he
  rw [form,cost_eq hb]
  linear_combination he + g*hd

end
end TransSigned
open TransSigned

theorem flat_transverse_signed_rigidity {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hsize : 7 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    (2*c-2/(r:ℝ))*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = (2*c-2/(r:ℝ))*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ part A X = X ∧
        ∀ i, B i = A i * X + X * A i - ((2/(r:ℂ)) * (A i * X).trace) • (1:Mat r)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have htc : 1 < c*r := by linarith
  have hp : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*r) hr'.le
  obtain ⟨X,C,hx,hx0,hc,_,hj,hcost,hgap,hres⟩ := flat_transverse_signed_split hr hp htc hsq hab hs
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,_⟩ := hab
  have h : flat A c := by intro x; simpa only [QUniform.f,Matrix.mul_one] using hf x
  have g := coarse hr' hsize hsq
  have n0 : 0 ≤ FlatResidual.cost C := sum_nonneg fun i _ => ep _
  have m0 : 0 ≤ FlatResidual.cost (proj A C) := sum_nonneg fun i _ => ep _
  let u := 2/(r:ℝ)*(2*(c*((r:ℝ)+2)))
  have up : 0 < u := by unfold u; positivity
  let S := ∑ i, (B i * B i).trace.re
  have ns : FlatResidual.cost B = S := cost_eq hb
  have he := form_energy ha hb hg ho c
  change form A B c = 4 * flat_transverse_energy A B - 2*c*S at he
  have inequality : (slope c r + 2/r)*FlatResidual.cost C + u * energy (X - part A X) ≤
      4 * flat_transverse_energy A B - (2*c-2/(r:ℝ))*S := by
    rw [ns] at hcost
    unfold u
    linarith only [hcost,hgap,hres,m0,he,congrArg (fun t => 2/(r:ℝ)*t) hcost]
  have n1 := mul_nonneg g.le n0
  have n2 := mul_nonneg up.le (ep (X - part A X))
  refine ⟨sub_nonneg.mp ((add_nonneg n1 n2).trans inequality),?_,?_⟩
  · intro e
    change 4*flat_transverse_energy A B = (2*c-2/(r:ℝ))*S at e
    have cz : C = 0 := by
      by_contra ne
      linarith only [e,inequality,n2,mul_pos g (cost_pos ne)]
    have xp : X - part A X = 0 := by
      by_contra ne
      linarith only [e,inequality,n1,mul_pos up (en ne)]
    refine ⟨X,hx,hx0,(sub_eq_zero.mp xp).symm,?_⟩
    rw [cz,sub_zero] at hj
    intro i
    simpa only [jac,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast] using congrFun hj i
  · rintro ⟨Y,hy,_,py,hyj⟩
    have hjy : B = jac A Y (2/r) := funext fun i => by simpa only
      [jac,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast] using hyj i
    have eq := jac_exact ha ht hg h hb hb0 ho hy py _ hjy
    rw [ns] at eq
    change 4*flat_transverse_energy A B = (2*c-2/(r:ℝ))*S
    linarith only [he,eq]
